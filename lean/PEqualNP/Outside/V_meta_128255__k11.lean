import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128255__k11_aux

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

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x131f131f131f131f131f131f131f131f131f131f131f131f131f131f131f131f
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xdddd1f1fdddd1f1fdddd1f1fdddd1f1fdddd1f1fdddd1f1fdddd1f1fdddd1f1f
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xdddd33ffdddd33ffdddd33ffdddd33ffdddd33ffdddd33ffdddd33ffdddd33ff
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xff00ffff5555ffffff00ffff5555ffffff00ffff5555ffffff00ffff5555ffff
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xffcc33ffffff33ffffcc33ffffff33ffffcc33ffffff33ffffcc33ffffff33ff
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0x30f030f333f333f030f030f333f333f030f030f333f333f030f030f333f333f
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xcccc0f0fffff3f3fcccc0f0fffff3f3fcccc0f0fffff3f3fcccc0f0fffff3f3f
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xff000f0fffffffffff000f0fffffffffff000f0fffffffffff000f0fffffffff
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xdddd131fdddd131fdddd131fdddd131fdddd131fdddd131fdddd131fdddd131f
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x30f030f131f131f030f030f131f131f030f030f131f131f030f030f131f131f
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xcccc0f0fdddd1f1fcccc0f0fdddd1f1fcccc0f0fdddd1f1fcccc0f0fdddd1f1f
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xffcc33ffdddd33ffffcc33ffdddd33ffffcc33ffdddd33ffffcc33ffdddd33ff
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xff000f0f55555f5fff000f0f55555f5fff000f0f55555f5fff000f0f55555f5f
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xffcc030fffff333fffcc030fffff333fffcc030fffff333fffcc030fffff333f
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffcc030fdddd131fffcc030fdddd131fffcc030fdddd131fffcc030fdddd131f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_15
def pairsG : List (Nat × Nat) := [(5, 1), (6, 2), (10, 2), (7, 3), (11, 3), (5, 4), (6, 4), (10, 8), (11, 9), (13, 9), (13, 12), (14, 12)]
def r1sG : List Nat := [5, 6, 10, 7, 11, 5, 6, 10, 11, 13, 13, 14]
def r2sG : List Nat := [1, 2, 2, 3, 3, 4, 4, 8, 9, 9, 12, 12]
def mpG : Nat := 0xfff
def pool6G : List Nat := [7726763671809]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00f0f0ccccaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf94e6b9de739
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80c6001e319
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_15 == dom_15) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 5 := by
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

theorem low_15 : Lower dom_15 roots_15 goal_15 5 := S_15.noCircuit

namespace S_23
def pairsG : List (Nat × Nat) := [(5, 1), (17, 1), (6, 2), (7, 3), (5, 4), (6, 4), (6, 22), (7, 23), (17, 16), (17, 19), (21, 20), (21, 23)]
def r1sG : List Nat := [5, 17, 6, 7, 5, 6, 6, 7, 17, 17, 21, 21]
def r2sG : List Nat := [1, 1, 2, 3, 4, 4, 22, 23, 16, 19, 20, 23]
def mpG : Nat := 0xfff
def pool6G : List Nat := [7726763671809]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb98739f587f6a35c435130c235f802e9
  | 5, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550055aa00aa0000ffff0000f000f0ee00eecc00cc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6854686442c46884
  | 5, 0, 0 => 0x6854
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x64f9b0fdf02cfdfff0ec
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x574a8b03ffc0cf0acfacc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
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

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 6 := S_23.noCircuit

namespace S_27
def pairsG : List (Nat × Nat) := [(17, 1), (10, 2), (11, 3), (10, 8), (11, 9), (25, 9), (10, 26), (11, 27), (17, 16), (17, 19), (25, 24), (25, 27)]
def r1sG : List Nat := [17, 10, 11, 10, 11, 25, 10, 11, 17, 17, 25, 25]
def r2sG : List Nat := [1, 2, 3, 8, 9, 9, 26, 27, 16, 19, 24, 27]
def mpG : Nat := 0xfff
def pool6G : List Nat := [12142057160961]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x12a4639d
  | 4, 0 => 0x9d277db139a0613537c7aded2543baa6085561ad
  | 5, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0000f000f005050505f0f0f00c0c0c0cf0f0000c0c0c00a0a0a0a
  | 0, 1 => 0xf0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x2630463084263742635442304
  | 5, 0, 0 => 0x26304
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf21cfe04afff0def210defb5
  | 0, 1 => 0xde
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa80cf854aff8ac6fc0ac0ab5
  | 0, 1 => 0x3f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 6 := S_27.noCircuit

namespace S_57
def pairsG : List (Nat × Nat) := [(17, 1), (25, 9), (17, 16), (48, 16), (25, 24), (25, 57), (48, 32), (49, 33), (48, 56), (49, 57)]
def r1sG : List Nat := [17, 25, 17, 48, 25, 25, 48, 49, 48, 49]
def r2sG : List Nat := [1, 9, 16, 16, 24, 57, 32, 33, 56, 57]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [27595584372993]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0000000303000003030000c000c000c000c0202020202020202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 58 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf23ff0cab7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf833cccaa3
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_57 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_57 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_57 roots_57 goal_57 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_57 goal_57 := by
    have h0 : isConstB dom_57 goal_57 = false := by decide +kernel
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

end S_57

theorem low_57 : Lower dom_57 roots_57 goal_57 5 := S_57.noCircuit

namespace S_58
def pairsG : List (Nat × Nat) := [(10, 2), (10, 8), (10, 26), (48, 16), (48, 32), (42, 34), (42, 40), (42, 58), (48, 50), (48, 56)]
def r1sG : List Nat := [10, 10, 10, 48, 48, 42, 42, 42, 48, 48]
def r2sG : List Nat := [2, 8, 26, 16, 32, 34, 40, 58, 50, 56]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [46360581767682]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 3 => 11
  | 4 => 41
  | 5 => 17
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x80e9213f7d3d874879094e966a4ae95e69ecddb86631a7e3612ed065386b3ba91b9550251b33a6e908d75a8a
  | 4, 0 => 0xdd5f84b4d2fd553fd2613793c1d74613ac74c98aa8dad1d5a7da44afa4e46f00a2d69ab9a14678529f8f37d79d4d275599d4bb177c91dd7079f579906cbdcae566383af16631a7e3648980e362ca987d5f4bd11c59d2fe4f57e82288565f419e51a959344aa78ac34208f37539a8a7db32a3ddf72c9e8e291eab79111e671e7b1d5f388d1bd657a31a9bd5af1836723f144dd02213a93b360d863f3a048e2057021daf2d
  | 5, 0 => 0xe3ab8e9fd2fd553fc94cecabb6f26b97a2d69ab9a036152673562fac5f4bd11c5ed914ca4c3906574b42de062736583c1d5f388d1bd657a31bac6aad10d86e840d863f3a
  | 6, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2020202020002014140000141000028280000202000050005000500050020202020202020341400001414000280028002808280c04040404040404
  | 0, 1 => 0xa000a000a000b40014001414140000028280808282d05000004000000a0a0a000a000a0140000001400000282800002800000404040404000400
  | 0, 2 => 0xa0a0a000a0a0a00000000014140002020200020202005050505000000000000a0a00000a0b41414141414000282800000000000505050505000500
  | 0, 3 => 0xa0808080a08080941414141010000282828280000282d05050504040404a000a000800080040404040000000280028002828282800000005050505
  | 0, 4 => 0xa0a0a0a0a0b01010100000000282028202820282400040004000400a0a08080000000141414141410141282828282000200005000500000000
  | 0, 5 => 0x141410101414101280028000000000000000000050005
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2380310034cc10032440ccb280314400c910830841cc610031440cc20403
  | 4, 0, 0 => 0x2c21004742100450910047026c040840da40991004409100450200f4084018451728040840164091103450211545040134491100440200f4
  | 4, 0, 1 => 0x50296448c21004882100444401347440134842100440210340803d84005100308402045026c0409110045027c445003d341004d847821004
  | 4, 0, 2 => 0x704013450210045020cf4084028444428040840274702126408510047021004
  | 5, 0, 0 => 0x140840114a8210054940840140702100450210061540840245002444011408428055021004d5408400f5714084014050200f40021006114084a40550294401405040134
  | 5, 0, 1 => 0x140911005
  | 6, 0, 0 => 0x5021004
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6318c60e7c631839ce7
  | 0, 1 => 0xc60e739f18ffc00c60e7
  | 0, 2 => 0xffc0039ff839ff8c63ff
  | 0, 3 => 0x39ff8fffff39f1839c07
  | 0, 4 => 0x39ce039ce7fe3fffff18
  | 0, 5 => 0x3ff38000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x94b84e12c696b8cb39a5
  | 0, 1 => 0x4e6ce1ef84f1a84e11a4
  | 0, 2 => 0xf380c613f01cffce03f6
  | 0, 3 => 0xe97f4fcff5b1250b3c0f
  | 0, 4 => 0x1fda0f9c84e83f7fd130
  | 0, 5 => 0x3adb0009
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_58 == dom_58) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 11 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 41 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 41 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 17 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 17 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_58 goal_58 := by
    have h0 : isConstB dom_58 goal_58 = false := by decide +kernel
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

end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 7 := S_58.noCircuit

def isoMv_46 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]
theorem low_46 : Lower dom_46 roots_46 goal_46 5 :=
  lower_iso isoMv_46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def isoMv_54 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_54 : Lower dom_54 roots_54 goal_54 6 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

def isoMv_60 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57

namespace S_31
def pairsG : List (Nat × Nat) := [(5, 1), (17, 1), (6, 2), (10, 2), (7, 3), (11, 3), (5, 4), (6, 4), (6, 22), (7, 23), (10, 8), (11, 9), (13, 9), (25, 9), (10, 26), (11, 27), (13, 12), (14, 12), (14, 30), (15, 31), (17, 16), (17, 19), (21, 20), (21, 23), (25, 24), (25, 27), (29, 28), (29, 31)]
def r1sG : List Nat := [5, 17, 6, 10, 7, 11, 5, 6, 6, 7, 10, 11, 13, 25, 10, 11, 13, 14, 14, 15, 17, 17, 21, 21, 25, 25, 29, 29]
def r2sG : List Nat := [1, 1, 2, 2, 3, 3, 4, 4, 22, 23, 8, 9, 9, 9, 26, 27, 12, 12, 30, 31, 16, 19, 20, 23, 24, 27, 28, 31]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [16557350650113]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 24
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x82a96cca
  | 4, 0 => 0x6fc9f9136354f0e34da3b8430ab183bf022cd21c
  | 5, 0 => 0xffde325cf6a0b129ef1030ebde766b04cd271d95bc37e22aa9e72701a53c8c18a0a9a5ce9faf90668b0a0cdd887f5fa9829cf62f7f482aa1685ce2fe64ff95c9441fe1cb3a0a7b0a319eabda2c11b02827b9bfe11e7c3eae122eed8510b18dc8
  | 6, 0 => 0xe39fa026c66c9accb98e8086b762f0afb41bdfa3aade5e7092b4184b7f5dffb96ad88ac6202fbf5614e17f6b0d59fc0a
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaff00ff00eeeee0e0fffffff0ccccccccffff0000ccccccc0aaaaa0a0
  | 0, 1 => 0xffff33333333ffffff00f0f0f0f0eeeeeeeecccccc00fcfcfcf0fffff0f0
  | 0, 2 => 0xeeee000055555555111111118888888800000f0fdddddddd22222222ff33ff33
  | 0, 3 => 0xffffccccffffaaaa000000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8203
  | 4, 0, 0 => 0x1316a4124674408274118a34208604
  | 5, 0, 0 => 0x408c3b28a0c3b94cc5dc6a2332ce511983aa88cc5d150230c0a230cf35119921ab44c3b944660e2a2830675330ee7aa0463b95a262c6a260d475
  | 5, 0, 1 => 0x331637aa04658d44c19f0a23316e5220433ab44c1d94cc1d9ea2331d15
  | 6, 0, 0 => 0xd08cc19d80d130675c88cc19d84660cf66019833bd408118675008cc3b944660cee6008cc58d44660cf46008cc1d944662c676
  | 7, 0, 0 => 0x2330675
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff9ba73f0ffc28fff33d7fffffff00ecfbcff0200200ecfbcff93253
  | 0, 1 => 0xfdffdff13043ffffc2accf13d5fffffff00ecc28ccfdffdfff33d7
  | 0, 2 => 0xff02002006458c00000000088a30000cc2800ecfbcff13043ffffc6b
  | 0, 3 => 0xffeefbeff9ba7300003d5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaa8ba33f0ffc00aacc300fffffc0aacc33cffcc300aacc300aa88200
  | 0, 1 => 0x33cff5533cc3fffff00ccf03c0aacfb3faacc300eefc3c0fffc3c0
  | 0, 2 => 0xaacc30055745cc55304c0aa882300003c3ffffc7fc0003803f5ffcc3
  | 0, 3 => 0xffcc33cffcfb3300000ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 27 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 27 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 27 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 27 then wireAt i else 0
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
  | 4 => 1
  | 5 => 35
  | 6 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc41d5230
  | 5, 0 => 0xfb16cbafeea19148e0c3f1ace05b7550d8f0e129cd39c9f0c53c7be8b9b42126af39eb00a55e3c6b984c59ce922f94168b2aac9d7f95d58876bb6257765854557070cc495e2e0e305b7242625234c12f4f6731104e744b38472e25f7466d415d4536ca05415ef7323fe406063f47ba24365280ab2d0c83e02c8644651f16380d1a79c0ee0530f65b00f24c71
  | 6, 0 => 0xea902df2e269044ad5d7a2ceceef2316c3e14ac6b96ea3a2aacb8ff0a78f08149dcd98c6974979bd8fd54a8762f72036599be9b2569c8b90564c935634b0cb8f2c356191258c480e24ae799021a8620b1f16380d1e29e5df09e2bbbd090d6eb4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8408000610000000008000e10000104400000e102003244080000001000184080000000000084000041102003244034041200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xd6c8ad9c9b8a79566386471662524321
  | 5, 1 => 0x6ab
  | 6, 0 => 0xb4bb4bb4b466444b4b4446b4
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 1 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 2 => checkCutEntry dom_23 roots_23 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 8 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 8 := S_31.noCircuit

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 4, 5)] (by decide +kernel) (by decide +kernel) low_46

theorem low_55 : Lower dom_55 roots_55 goal_55 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 4, 5)] (by decide +kernel) (by decide +kernel) low_54

namespace S_59
def pairsG : List (Nat × Nat) := [(17, 1), (10, 2), (11, 3), (10, 8), (11, 9), (25, 9), (10, 26), (11, 27), (17, 16), (48, 16), (17, 19), (25, 24), (25, 27), (25, 57), (48, 32), (49, 33), (42, 34), (43, 35), (42, 40), (43, 41), (42, 58), (43, 59), (48, 50), (48, 56), (49, 51), (49, 57)]
def r1sG : List Nat := [17, 10, 11, 10, 11, 25, 10, 11, 17, 48, 17, 25, 25, 25, 48, 49, 42, 43, 42, 43, 42, 43, 48, 48, 49, 49]
def r2sG : List Nat := [1, 2, 3, 8, 9, 9, 26, 27, 16, 16, 19, 24, 27, 57, 32, 33, 34, 35, 40, 41, 58, 59, 50, 56, 51, 57]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [47464405074177]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 10
  | 4 => 59
  | 5 => 316
  | 6 => 202
  | 7 => 20
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfe581802f1b0caf1d6fe6583bf7c7f70a81197eea3e2bd64a310884f810506757df9cea95e5bd77a
  | 4, 0 => 0xfed75174fa9739b0f0965451ed4bdfcbecaf806eea004001e504b41cdf42dab4ddbb7687dcc67213d7c05570d4cfb2d5d05b88c7ce233f0dcdfaa86bcdf8fe8cc8ab7d33c8905a6ec2272f73bf2d5bdbbef241a1bd02c869b900eb4eb7e7a714b4557c33b1aacc30ad56a457ac4b35c4ac268bc1a5bb38529a747e4096a04f25908df4958973f3ee8917d9f084dddd9b821eed227fca95067d200db67adb9ea779e169e0790c0e8270380af86fbd63b06e6b5eb345af9e363ffcb8ff3a592af938e0cb92366700bc2d529d8c282552ec23f4b50a20184f8f17eb668c0ea970fd0102c80500558c760028de5f
  | 5, 0 => 0x32f20146323af54e319a6c5230dd009130ca2b2730c6c19f30720a492f965a702cb6ac0a2bc2ee7c2a63c2a829ef61a129de22a2299a3a06296f675e293fc9ca2809c626271230da25f7f12b25c99863247a3e0f22bf99d82216872f21e915ec1f30b2cc1f2623591ed770c41df403e01df125b31c4674f31a72a88318f3e83f162fc7a015c7fb3814af578d13fd0a5713dfcd0312568bde124ea32510e3eabe0ec25d240e60bc6f0d2ab8cb0caf6c2a0c9e133c0bd44e960a9bda5a0a8f6a1a0a3946ef099b034a0970e87a081183ec07fcd72f058c3e3204ac3d3b046a804903f2801b03b2692f0323eb3002d38e6202af0d6b02689f29014bd0ba011cc0a8
  | 5, 1 => 0x637f2fb65fc7fb5f5f8125185d67bf9f5bf860c45b794efd5b69c4165b2dd11a5a4b690859de76c659ae197f598430af564f7c0155d9ab8c55b3538c556ba3f054becfbe54346e5954040d5252032a865119cf7950c12a9d4fd137024eb082074d777a8d4bac565649f3c76b495c8eb1487524fb485a4e39476188a847290ef0462b7d4e43337a4a4303830042d189e242acfd5442a7690242a6846641cd7f5c419b863e416d69e3413af6e7411d35d140fa4233403f48373e10334d3d8a7e9e3d0786323c077c433b3c1f3f3a6c66fc3a314f703966549738c7c42b38685b0e3837c71937f02343369e1a4535dc8f6b35210d4034a5f698347924853370f8f2
  | 5, 2 => 0x9bf082a39bebc4eb9ab542f8999b26b299040e1696b7c0dc969329ab9522cd0194a6102493bde42e935e51fb91715b768f22fc178e567ae08e5206b18d33ae2f8c1ea3f18bc1a5578ae8a04d89eb17d98907ea188846172f8824120787b2ce1f86c09ff186aea3f885356fb98515a6e08495eeef839bce478330e103829d838f821fe9807f8488637e6494de7be98a3f7b6127ac7acb46db789a912e7897b30175c1faad755288dd737de4b373178fa4730d0031728a884f7175ad2e716bb4fa715d64c870ada45970a1fee77042ecb5700f79c56eca8d4e6e552a7a6cd928816c8b8b0c6b3a5b42688ecbde68746290670f24d166f89fff65dac4d6644edc41
  | 5, 3 => 0xcff9b2d6cff69f54cfc9c4e9cf3cdf96cd14a6afcd046672cb9ab7c8ca86a984c93965b5c6d8725ac6d5942dc6ad9d21c55291d2c429c98dc35e6a0cc2b16a26c28dc01ec1faa31ac0373adbc02f8ce7bfb7ce64bfad786cbcda9d9dbb4f8b5dbb0d48e2ba79df97b9bd1fd8b9b86d71b9867453b7dd73d4b74e9fdbb61c2d90b593daa4b50b8a3fb4557c33b44bf289b3bc70a3b3b99276b3aed837b37b928db2c1d8c0b24db5ceb16b982ab0c56063b06d8ab0b013c0f0af9b47faaef5e5c7adc5539ead6b0d87ac3509e3aa25e363a952a3d9a8a5ac96a6f5d577a63f0f80a42e1b45a3e9087fa3bcd53ea277d8eda25839bea09b67bb9d14da0e9d059c39
  | 5, 4 => 0xffbcd489ff3f2d48fea07c99fe9d9e6cfe447522fcddec59fb64177ffb25ba5cf9fe3df3f990e071f98e0244f9447e35f85248f2f7414dddf58f77d6f5502ad4f3423218f23ed654efd2a1c3ef4c9d72ef41e333ef1ca628eeeaad0aedabdf27ed6608abec183bb4ec0241b9ebba4b0dead8c031eaa7b8eee9cc7a15e9585e9ae906cd10e88cecfce84c48bbe7a4c106e756e958e6e23c3ce1813b6be023cc2fdf9364abdf8c3ce4df8a1c1add0fde50dc89deb8dc1f87cfdacd947fd91c4c91d91be07fd86d09fed7dc11a4d744321bd5f85369d558ecf2d30638cad2d3d01bd1a6ffc1d15f570dd0f9fb18d0cdef10
  | 6, 0 => 0x4c2eb4744a002b7b48727a0247f8c45244c40fa444782f5f4446364143e5a6ea40f90cd13f6af7753f6479383ea163cb3d45a29b3be970a93aa69dd83a988a8838685b0e385ec8e5380242eb31a80ded2df7e5342daf2dd92cc19fda2c72e1272c4877812b7939922aeca9292adb6a2a2ab4762928a53d0b2395a0e32313ceb721d2f2dd2191763b1fe660b91f67255c1f65d2121c69f4651afd6b9b19da406216d7f0e015ba0beb134e83c412948b9b128d66fb11b4676c11ac5fa5110cd4ff0fd568ce0ea45ded0e1cb4050ca4cb440b9921e20a625f7c0994c1c509310292091720e506a72c5f068985ba0323eb3002ba013b029e0a34021a083001747920
  | 6, 1 => 0x9c1bdd469bdfa12a9aa99d869a34f06a9712c06a96800abe949eeb8492590b0992032442912c7f738be91fc38b8e7110895ee120889e72828850daf38593367780571aa07f60166a7cb2496b7c8c19e3795292f6777c7dbb772c837773f2fc8a73cc786973c631b0734caeea730a8292721ce74f7216ab467130ad8f702d51cb6dc3019c6daaec266d3b18e96d0b219f6cd928816cd59d716acdbb5f68b6b4d468420393670f24d1670c46a465a16025640fd9c661acb038604c94185f5742815f4ab62b5d7897915cf4d25258f63c6558f1d00355ca8d1b5436e9a85347686952c575da523241d651be7225519c681a501b71054db5d9b24d82162a4d0b6786
  | 6, 2 => 0xf5a25667f3410454f1474e22f126980cf0dd32ccef5a3071ee82f3c0ee6432c6ee31682ceac8395dea01995be8c92918e63fe7e1e3c4be77e17805f1ddc13115ddb676d6dc502ae6da90f8f0d9ec5d2dd91c4c91d7ccf23dd772ac26d6e04b7ad6dc53aed64c046bd57ca830d579ca03d4e77a2bd3d117a3d3bcb625d2ad4b35d0fd7416d0b1d339cfd7de03c9193029c77c2abfc72c658fc6ba47ddc3c051f7c1a9de74c0b515ecbf67a6ecbbe5f767bb78fa15baf32166b99e7f7ab92a9ab6b796f743b66647b1b6264290b4929f1db356ac17b30f88b7b0895a51aedfb9e6ace18048ac88a463a5a38837a29f51a0a2965c229d1f6fec9d1f2e439d149ed0
  | 6, 3 => 0xfd3ce970fc34942dfba20aa8fb2b1550faca85f9fab971d8f9248aaef6862e78f6194ea3f61500db
  | 7, 0 => 0xff8168a2ebb17d13e4fac21bdf9b2bafc5e73fc9bb341e12b5f0be62a967b509a693b882a1841c5a9d544d899113e5437a230fa4771306257407ca1a6ecbae435bafac8c3d562263208dcd1710478680
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000e0a0000f000c000c000c00f0f00000e0e0000c0c0c0c0c0c0c0c00f000f030f030ff0f00000f0f0000f000f000c000c00c0c0c0c0d0d0d0d
  | 0, 1 => 0xf0f0f0f0e0e0e0e30303030303030300f000f020e020e3030303020202020000f0f01010f0ff0f00000a0a0000f000f0000000f00f000f000d010d01
  | 0, 2 => 0xf0f00000f0f00f0f0c0c0c0c0c0ce0e00000e0e0000f0f0f0f0c0c0c0cc0c0c0c0d0d0c0cf0f0f0f00000000f0f00000c0c0000f000f000f000f00
  | 0, 3 => 0xf0f0f0f0a0a0a0ac030c030c030c03f0f000000000000f0f0f000000000000f000f000f000ff0f0c0c0e0e0c0cc0c00000c0c0000a0a0a0a0a0a0a0a
  | 0, 4 => 0xc0c0c0c08080808f0f0e0e0e0e0e0ef0f0f0f0e0a0e0af0f0f0f0c0c0000f0f0f0f00000f0ff000f000e000e00f0f0c0c000000000000f0f00000f0f
  | 0, 5 => 0x3030303f0c0f000f0c0f00c0c03030c0c0303f0f0f0f0a0a0f0ff0f0a0a0e0e0a0a000000001010101f0f0e0e000000001010f0f01010f0f
  | 0, 6 => 0xf0000000f000000c0c0c000c0c0c00f0f0c000c000c00f0c0f0c0f0c0f0c000000005050505f0f0f0f0c000c00f00000f0f00000fe0a00000e0a0000
  | 0, 7 => 0x3000300030003303030300000000e0e0a0a0e0e0a0aa0a0f0f0a0a0f0fe0e0e0e0e0e0e0e00000000f0f0f0fe0e0f0f0e0e0f0ff0f0f000f0f0f00
  | 0, 8 => 0xc0c00000c0cf0c0c0c0f0c0c0c00f000f000c000cf0f00000f0a0000f0f0c0c0f0f0c0cf0f0f0f00000c0ca0a0f0a0a0a0f0ac000c000c000c00
  | 0, 9 => 0xf0f0f000c0c0c00f0f0c000f0f0c00f0f0f0f000c000cf000c000f000c00f0f00000c000000101010101010101f0a0f0a0e0a0e0ac0c0f0f0c0c0f0f
  | 0, 10 => 0xf0f0f0f0e0e00000000f0f03030f0fc0f000f0c0f000f00000000f0f0000000000f0000000ff0f0f0f0f0f0a0af000f000f030f03e0e0e000e0e0e00
  | 0, 11 => 0xf0f0f0f0f0c0f0cf000e000f000e00f0f0f0f0000000ff000f0f0f000f0f0000f0000000f000000000030f030f00000000f0f0c0cf0c00000f0c0000
  | 0, 12 => 0x101000001010000f000f030f000f03f0f000f00000000f0f0c0c0a0a0808f0f0f0f0e0e0a0af0f0f0f000f000fa0a0a0a0a0a0f0ff000f000f000c00
  | 0, 13 => 0xe0a0e0a0e0a0e0af0f000f0f0f000f00f0000000f0000101050501010505f0f0f0f00000f00303000000000000f0f0f0f01010101000030300000303
  | 0, 14 => 0x3030000c0f0c0f0c0f0c0f00c000c000c000cf0f0f0f0f0f0c0cf0f0f0f0f0a0f0af000f000a000a00000030303030303f0f0f0f0f0f0000
  | 0, 15 => 0x3030f0ff0e0f0e0f0e0f0ee000e000e000e0000f000c000f000ca0a0b0b0a0a0b0b303030003030300a0a0e0e0a0a0e0ef0f0f0f0c0c0f0f
  | 1, 0 => 0xf000f000f0f0f00a0a0a0f0a0a0a0f00f0f0f000f0f0ff0f0e0e0f0f0e0e00000000f0f0f00e0e0e0e0e0e0000105010501050105c0c0c0f0c0c0c0f
  | 1, 1 => 0xf0f0f0f0f000f00f0f0f0f00000303f0f000c0f0f000cc0c0c0c0c080c08f0f0f000a0a0a000000f0f05050f0fa0e0a0e0a0e0a0e003000f0003000f
  | 1, 2 => 0x300030003000300000000000000f0ff0f0f0f0f0f0f00f0f00000f000000f0f0f0c0f0f0f0c00f030f000f030fc0c0c0c0f0f0c0c000000005050000
  | 1, 3 => 0xf000ff0f0f0f0f000000303000003030000f000f000f000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x5010e302040d302010c301040b30a0904302080430701043050604305040330201003
  | 4, 0, 0 => 0x1d15041b412021e1840f05010441405010441d10150e41c10150441205041b4121a101941204181741610150440510010441402100041202101341205100e4110a100440f02010e4
  | 4, 0, 1 => 0x205010441f0209044120710044020a01044230a100441402100c40f01042041205010441405220441f09042040f02040341605100442110150441f01042041410040b41f0204034
  | 4, 0, 2 => 0x2c09042042b02010440201042a42910150441205220441d10042841f02012741210040b42405100442602060442502010441110150441405100e4120510044000501043240a10044
  | 4, 0, 3 => 0x2c02090443502341841f02010e41405041b40201043343207100441231041841d10300440510042f416022e18412102d184
  | 5, 0, 0 => 0x4210041820512021004415120240183f50204183e1b51202100e0c5381d3704185211004182051f02111004525320210045021d103d045230210041850f1202100e51d10043c205023b041b3a51202103904512383736185
  | 5, 0, 1 => 0x12024901045121048184752302103b0450f021110045140246101851f021001045140204184551f1243101951f124410045100418202f5020104182f51402101504543111004185431d10191851f123837045120a1037045
  | 5, 0, 2 => 0x320201041851410043c205120210500452310180e205160210180e54f021004185124e37041850f02100104512020a041b5120236181b54d0204181b514024c041851404181b2051202043c1b5024b10041850210044a3a5
  | 5, 0, 3 => 0x12025504185141f020104512024c191852b02111004512021004285023440183a5120201180e5021d1036185021d10043c5121015042050210180e545143837041851237041853552120a100451402510418532100418205
  | 5, 0, 4 => 0x124c04182051202100e3351202044a1b5021004185a51202223b0451c0210180e51f120510045021004182f50f1202041b5021004185951238580418557120210045021d3b041b51f12021036502100418565141f1004205
  | 5, 0, 5 => 0x1202100461512103b0e2050f141004205111004182051202100004514120510045140260041850f14020104502110104185120249100455f02010418512025e3b0455d0210041852102103b045125c04185b502180e1b3a5
  | 5, 0, 6 => 0x2180e3e1b56324021004514020a10045650204181b5140210043c5381c3704185230210180e5120a100419512640210045021d10044a502103b042f5631202100451f6202100450f1205100451202103004512103d04205
  | 5, 0, 7 => 0x21d34401850204181b54569120210045121a02100451004183e20512101918685120204184552304181b20512021004675160204181b51202464018514023b041b5103b04203a51202660418512025840185022e04183a5
  | 5, 0, 8 => 0x126e04186d51f23100420514010418205021d180e1b5140210044a51c0204181b5120210046c5021110041856b100418205001405100441f1202344050210180e6a512024c0418514020418035140205100452310043c205
  | 5, 0, 9 => 0x141f0210275731202720450211103b04516020604185210210180e51c02103618512024c3b045123b041b205021004187151f12020e1b570111004185120a1004205121036182051202510418502106f043a51202041b335
  | 5, 0, 10 => 0xf121004205120260041850f120201045142b02100451d103b0420578100418205021d2e04185140210042a521024c041850f140222045230204181b50210180e2f51238373b045021004187751202761875574111004185
  | 5, 0, 11 => 0x25104182f5240204181b51f230210045120210047b543211019185120237361856b021004185120210187a51402180e1b512026f041b52902103b04510180e203a51210044a205230210043c5121004792051f12022e045
  | 5, 0, 12 => 0x1610041820514103b042051402013b045141f02100e5021004187f510180e3e2051234401820514021004335021d106f045001f020104435021004185120210150e51602101918512027e7d04516023410185120204187c5
  | 5, 0, 13 => 0x21015043a502100418835001205100441202108204512024c180e512180e1b20510041820545000f02010441205103b04578021004185241f0210045210204181b512021004815120204180351202108018512020510045
  | 5, 0, 14 => 0x12021004865120904182051f12022204512381015045123837180e52512021004512103c0e205120210040c5261602100450204181b2f5120104182050f1402100e5021110180e5123804188551284101504523090418205
  | 5, 0, 15 => 0x1f0210042f510043c203a50f1202220452c1210042051402490104502103b0e3a5122e04182051f6202041b51f12100e205024c04183a504181b203a502870418545121004203351d10180e2052c2310042051c100418205
  | 5, 1, 0 => 0x1f1202108c5128b02100450f12021027523100418205431019183a5120210048a5120215041b512103904205120204891b5320204181b5122b0210045383704183a51202041888512434c1918502103d043a5120210042a5
  | 5, 1, 1 => 0x321f021004523103b0420512020a100e51602103b0458f0201041851410180e205021d101504512106f04205140201180e51202103c0e58e02100418523020904185121004412050f0210042f5141f02041b5128d04181b5
  | 5, 1, 2 => 0x1402491004502109104185124310150451202013b04512023d041b512043c1b2052410041820512023b0e1b502103b045450f1402041b5021104181b5001d10150442c2302100451d103b150451202090418512021004905
  | 5, 1, 3 => 0x21d103b0e50f1405100451f12024c0451f12041b2051c02103b045021036183a5124319181b5120204189250210043c3a5021d4c041851d04181b2052c120210045
  | 6, 0, 0 => 0x12021004182f61f120210370461202103b7d046021d1004401861f1238021004662120204181b6021d10370418643021004183a61402100104186129302100418638021d1004186002302100418512100418205b612023410180e612380210361861243024c04186
  | 6, 0, 1 => 0x701202103b0461f12020a1004612027e103b046741202100418614120204181b6120294100418602100419183a60024021004185124310370418602341004183a6121004180e20600140210180e512021004186d61f12021004406001202106f0451202103b041b6
  | 6, 0, 2 => 0x21004182f58f120210180e612023404181b6001210180e2051402103704186521f12021004612021004185b69512021004186120210180e20612430204181b6143802100418612021004185363212021004186001f1202041b500021d04181b5124e021004186
  | 6, 0, 3 => 0x120210180e1b61238100418206021d34100418600140204181b500100418203a50f1412021004612021110041865f120210041861f12430210046120234104018602100418203a6120246100418612020419181b643021d100418612025810041860f1f120210046
  | 6, 0, 4 => 0x21004181b3a600141f021004570120210180e61202100418976126e0204181b600120210150451202103b1504600320210041851f120210041961202100104186381c02100418612021004189661210044018206021d1004191861f120234100461210370418206
  | 6, 0, 5 => 0x8f120204181b61238023704186001202103b0e5000f14021004500021110041851402341004186120210043c206120210760418612021098041860012024c04185001204181b2051f1202107204612022e1004186120204181b2061443021004186125c100418206
  | 6, 0, 6 => 0x2103b043a51243100418206128402103b046001f1210042050012431019185001d1004182051f1202100420612430210191861f12021004336120237044018614121004182060012383704185021d1004182061412020104186001202103d045001210043c205
  | 6, 0, 7 => 0x12021004189960014100418205001402010418500120210043c51f120210041b61402100418206120204181b6d670120204181b6021d1004181b612100419182061234100418206120210041868612025c1004186120210373b0466212021004186123802103b046
  | 6, 0, 8 => 0x1202103b044a614021004181b6000f1202100450f1202103b046731f12021004600021d103b0452312100418206141202103b0461f120210042761238023404186120210180e9760012023b041b58f14021004186021004180e3a60012020a100450012021036185
  | 6, 0, 9 => 0x120234401851210480418206021d1004180e64321021004186120234103b046701402100418614021004182f612021037180e68f1210041820612380210180e6120204180e1b61202100418856000210180e3a5124302103b0469a1202100418600120210044a5
  | 6, 0, 10 => 0x21004185451210041820476231202100418602100440183a600231004182050016021004185001402103b045126e02100418602103704183a674140210041861202104c04186121004181b2061f120210040e638021004183a62302100418206000210180e3e5
  | 6, 0, 11 => 0x12022e04185001f1202100e524120210041861202103b04206000204181b3a5001202100433512021004189b612021004183f600021d10180e512027604181b614120210180e6120210180e996701210041820600120201041851238103704186001202180e1b5
  | 6, 0, 12 => 0x8f1202103b04612020440181b6120204181b75614021110041865f14021004186120210480418612023704181b60012103b0420512380204181b612430210180e6
  | 7, 0, 0 => 0x14021004185120210041918612023410041861243021004186001f12021004500021d1004185141202100418600120204181b512021004401861202103704186123802100418600021004183a500120210180e512021004180e6001202103b0457012021004186
  | 7, 0, 1 => 0x12021004181b68f1202100418600121004182051202100418206
  | 8, 0, 0 => 0x12021004185
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03fc843f00def03fc843f00def03fc87c0ff210fc03783f00de
  | 0, 1 => 0xfffffffc0ff21f03fc87c0ff210fc037bc0ff210fc03783f00de
  | 0, 2 => 0xfff1f7fffc2dec02f487ffc2de0fc037bffc200f0308003f38fe
  | 0, 3 => 0xffffed7ffc7dff030803ffc200f031c07ffffff00000032abdb5
  | 0, 4 => 0xfc0253fffffffffffffffc200fff0b783f38fefff08003f00de
  | 0, 5 => 0xf4843f38fe0000003fffffffabfed4000000fff0800ff42de
  | 0, 6 => 0xe0803f00defff0b783f38fe000012bffc2de000e08300bd21
  | 0, 7 => 0xf031c07c0c200caaf6d73fbdffcfef7fc003dffcfef7ffffffff
  | 0, 8 => 0xfc03783f38fef030803c0ff21fffffffffc2decfef7fc3f00de
  | 0, 9 => 0xfff0b7bfffffffff08003f38fef030800c04200cfef7fc3f00de
  | 0, 10 => 0xffffc843f3dfff031c04003d210000003ffffb50fcf7ff3fbdff
  | 0, 11 => 0xfffebf83f38fefff08003f38fe0fc0378003d21000f7fc003820
  | 0, 12 => 0x30108003f38fef030803ffffb5ffffed7ffc701caaf7fc3f38fe
  | 0, 13 => 0xcfef7ffc0ff21f031c04d5424afff0b7bc0c200fff0800000000
  | 0, 14 => 0xf487ffc7df0000003ffffffffffffc3f38b4000f487ffff21
  | 0, 15 => 0xf7ff3fbdff0fce3fbc0c701caaf6d7c0ff21cfef7ffffc2de
  | 1, 0 => 0xfcf7ff2abdb5fff1f7fffffff000f7ff3fbd2130108003f00de
  | 1, 1 => 0xfffebfbffc200f03fc843f00deffffed43f00decaaf6d7c0c701
  | 1, 2 => 0xe0800000defffffffc0fa20fffffffc0c7010fcf7fc000000
  | 1, 3 => 0x1407fffa20f03fc843f3820
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc0d302b030c0fc0d3017314c650f3cfff03fc0af0c301731fce
  | 0, 1 => 0xfffd3de8ceb3950f10de8ce03103f2cfff03480af080e2bc3bc8
  | 0, 2 => 0x5301ce3f334c6dc0d303fff4c65cc7f1bffe000fc0d302bc38f8
  | 0, 3 => 0xfffd2d430d3c1fc08003fc200050f1c1ff334c65c053032ab4b5
  | 0, 4 => 0x5cc5213fbb4f7fffd3d7fff4c0fff80febc30f0fcc80000fc03f
  | 0, 5 => 0x2ce7fc3cf85f353e7fff4bffead3d4000b08fee80008fcb3f
  | 0, 6 => 0xac0e3017014c0fc0c303ff3cfe0002d2bfff0c0acfe31f3034c0
  | 0, 7 => 0x30c068ce000dead3d72ff4bfdeed3dc001fffdffd3fffc3ff8
  | 0, 8 => 0xc001bf33cc650f101bf03cc0fccff1bffe006cbad2f43010c0
  | 0, 9 => 0xff0d303f03fc0fff901ab038c0fc0c300844b08efad3d57fd4ff
  | 0, 10 => 0xfffd3000fcb3f5cf5f1c001fc000f001ffffff5af0efe77834f0
  | 0, 11 => 0xffff3fab838f0fff801ebff8ff03000e0000f3f0007f1bf03cc0
  | 0, 12 => 0x2002c02bcf8f9fcf8003f33484fffd3d7ffe707caad2febc38c0
  | 0, 13 => 0xcead3d7f3ffc75001c00854b0afff80e2802000fffac200cc039
  | 0, 14 => 0x2c0173d7c750c101bffffc6ffff3f6bc30b00332ce7ffffc0
  | 0, 15 => 0x2cffffbcff8e0c3c1430706cbbd2f68c2b38caed2dffff4ff
  | 1, 0 => 0xaf0ffe32bf4b753f1cfffbbff70007fe37bb4c03152c2973d4c7
  | 1, 1 => 0xfffe3e3ffe039fccff197314c4ff0d2c00fcb7fdaed2dc03c307
  | 1, 2 => 0xa30a0e000003ffffffe3f038c0ffcfff94fc73f5cc7f18000b40
  | 1, 3 => 0x1c1ffff8c0a00ac02bc38c0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 156 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 156 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 156 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 156 then wireAt i else 0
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
  | 3 => 1
  | 4 => 26
  | 5 => 273
  | 6 => 242
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xb1aacc30
  | 4, 0 => 0xf2a39831edabdf27de1d068fd5998fbdd35c139dcdbde177bf29fb6db37b928da3e9087fa25ed29ca035570689071c717d7d876b726b694b6b3a5b4253880b344c7be1074c2d449546d737d33a98ea01284a68f11b280738141ec9bc13683c43122c43fa01218b36
  | 5, 0 => 0x3464bc65338667e632ab765b31ebfe9b303772052fa0e9e32ed5a54f2d550dd52cd726502c2f71302b65acbf2af518f42a3a5d15298a51db2948109928158c9e278b0a2527882bf8276613ed27175ea5271367b9270a947926135beb241ff7f8236f0c5123629c1121db4638208dcd171ddcc1a81d91572b1bc716be1ac867ea19da406219cf690419b7a7551717e8fc16e1e88816a330a215ef901915427bc51512d3df13c34dbd13b48cd712f75a3412d87c490f350b180f0dd5830f0260ba0ec24c770d8c48d30c5070560b8f4ac20874a9a60803dc53072dc2c40658de2f05d7e688053ff4f804e4ed2a04d804300318d71802cf87b102a7710a02352515
  | 5, 1 => 0x7b56163f79847222777c7dbb7763580276467a17759d9e3f72724afc70c61629702d51cb6ecbae436dc4c34d6d0b219f6a8a0d7a6a3ea2fd69a212f167c27c2c66878c3464d62f5664d2d4c664aa46fd623e14e260d437a75ff288a35f3956a25e59ab775d9084245c5b867e5bafac8c5b2582da5b0017465aa1df3d58cbca0256370fcf55ca8d1b55a5bc8755280fc35459ced953f97ddf53880b3453476869530a51dd5034b3544f237dfa4e2874c84b768b284a5557734918c58e48a7fe30485e7118485b92eb461e16cb438e0c00428a6098424fa23941e716d64068fb643f37f5393c69b05e3a3c3ce739ce784a3915742237f8630f36cc99083496b4b0
  | 5, 2 => 0xb61e3bbbb5271f1cb3fc977cb24cc05db2341c6ab1591820b0e84acdaee8aad9aead4d80aea00b2dac873576ab4b065baacdb6aea8a0e90ca8474ca5a7ffce91a7adadd0a693b882a440a3cba3c3ea75a2e45ba1a1d55b95a1841c5aa07b4c54a05c82bd9ff4b43b9f064ba89e3d16699e325c2a9dcc49169d21b5ba9d149ed09cffa2669cc8465c9ad1f2b49aa99d869a34f06a999831e59848d7919491ac19932930899179596a9113e54390c9f8af8fd7308a8e2319bf8c5796ff8addff53886e8a9487e253258780e85485ffff6385c2bff484c472ff844a608d842a729e83b4947d81dbec117f7fb8ca7f1c8f7a7e63eb177d2eed717bf8e9cd7bf4df69
  | 5, 3 => 0xe97dba26e56f3e5fe4fac21be4733777e438b792e4118637e3c4be77e3a0b8e4e288e073e1d9f803e1cc03b7e0ff092fdfedccecdf313b5ade0521c3ddb676d6dc55676cdb80dfcbda75e7a6da661be7da5625b6d97fc8e3d8489458d7ccf23dd7574a9bd725c2bbd6f88327d6f1a2aed5957919d3c0077ed3a77301d33081cdd31070efd2ad4b35d22c7f13d09239d4cff1a5fdcfef02f3cf80b473c9f5e4d0c9b624bbc8913eb4c8327981c7790d20c64a0e62c64533a2c619ea27c5e73fc9c518ece7c5140abec39fd084c0ccab5abf107d5cbf05c31dbdddf961bcd3013cbb26f8abbadb6f9fbaa54692ba6b98d8b9b444e9b91c3e84b82ab85eb6264290
  | 5, 4 => 0xfce87bccfce7d46cfb298ca9f974dc8bf8e44062f5a25667f4d6245ef4745e8ef45af9a2f3e3d7e2f2feaca4f2ed2880f23739f3f223f341f1626d96f051ad01f043a478
  | 6, 0 => 0x41bbbb9d41a37f50408ebacf3e7591563e70bac73dffed743d5622633cfef8d33cfbeaba3c55fb053a9ef4f83983e33f3915742238c9eb16378eeb793648f6d534e5a55134c5507734996d143483af6e345281273107eeb32fd609292f4793972eb3dbda2cd726502b11d46e29dfe90327a96b34249d61082397bb5722e0944b226cfde91ea56eaa1d626ae71cf4c71f1c311d641c2d5a561c2b91e01c2883c71bc5544f1a7060ed19c45e54170178b315862d3b14ecd21f108281e21036f8d60fef5db80fb6f6d10f0260ba0e6d31dd0e5af45c0bbb60490a8b09b909d5b74f0911589f090c821007e169e4065d060b0657c9850620e99a0444341003876782
  | 6, 1 => 0x7990861f766ca3b6763821f075b96b537516ee3b7493c4e07361c2ea7348ebdc7344154d7263318a7218fd2171f4eae17025b56a7010d4096fb458d16dbcc28b6d380ad06b26dd0e69e39a5d696d0a13696607d3634ac249620001ae5fa23d215f4421ba5edd3ff35e119dbf5dd032dd5d6d0d235d38c3005d0e41fb5d06a59a5bf39d3a5b725beb5af908cd5a1c091959ec11cf5862526c57c4286056fd873c56370fcf5557166154a8fd2553660379518fca97511efd44501afa8a4ee98b7b4ee5c86d4ee18ec04ee0f1de4c2c264e4c0bcfb04bc13e3c4b7aca9c4a5987c1495a244b494e4b3548d48d6a47e460474638bc0344ae57254370c8e142ab3da9
  | 6, 2 => 0xc025d92fbffd4df6be681753bb2aee5ab960281ab82ab85eb62466a4b5f8d179b453c10cb3e83135b32afe92b2a3e9edb038cdb0ac2d6267aa1a58f5a9833453a828d88ca7d8de48a7368c10a576a76fa4a5e337a3ff4a9ca3f04d9fa3954a7ca30732c0a2c94220a1d413bfa15648f7a01711039ff078e79c836a5997400aa9961dd6119491ac1994177c4092e607d5925c6e2e9257979f9195ae0a907948c5903d756d8feb42498f8041d08eebea598da572488bae7c018ab701508a7c96778902944a8715e09a8663251d85ffff638342d4db82d368a181729c49812576f38114018c7f95e64c7ebb14a77ea399d07e3e48a57e3338b37ccd0e8f7bb00366
  | 6, 3 => 0xff8168a2ff7f26a1fe8d4fd5fdd207b7fd1d9b12fc4496c0fb1cd9a6fb02aea3fab0dc02f43b0172f196d2c7efa8af33ef6113a7eec460d1ecb908c5e7ec2142e6e07e95e59d0667e3671ea8e0d0b4e9e021f484df9b2bafddca13cbdd36efa1dceac13fdb824017daf47542d7735298d6572792d64db893d50c53cbd4ec02b3d0c36bd4ce1d5439cdf7ec3ecd00c95accbf8a6fca1aedeac84a408cc7074105c6d05b76c64a0e62c60bfdbac5dd817cc59e75ecc4539c56c4261685c2e08f1ac0ea77f6c03d848a
  | 7, 0 => 0xff13f26af051ad01dd329d31cf7e460ebc640ccdbc5f363e9374a8b289a9dbc07d6da21878f12a1a6cb2dc48638b81de4638bc0343cbfcf30f0260ba0d6ebd47
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1a001100000c1018800006090a4000000000002000000508080000008400000501c4000032006200000000308080108314800000001c20200204c82000000000000000c8200802906080c60081420c130064a10609800010430480000001082034830402300a09904018015412304c02128418260151320803000020864900800d01048042c8418260000430412012a9200718000108304802906888060108410c1300
  | 1 => 0x6088000100214800006081440000000801000000007080000c1008800000301c400002040a2000010240100000c802880000000142000021484200001920510000000320400006810a40000000c410000208409000000602880000428144000032002200001824090000000324404000001820200048c12000000403100000001044040068880400000080e2000000405100000c930480000000902020000000001
  | 2 => 0xc9100000002008000000210400000010a20000000c5100000002088000000018400000010220000244062000010203100000c821080000429904000032406200001a24010000085018800004081c40000424c1200001020110000051200800004281c40000324022000012001100000900388000042804400003440a20000202641000004110080000681024000000002101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x21208448061e38686182c50904203860c10005080c101
  | 5, 0 => 0x388141c389d31c4c95223444ca932a8501f3c74e1b3464c172c54a13
  | 5, 1 => 0x24d103338c98826054e023634f1c5eb902d58acc9c54a4e134681028
  | 5, 2 => 0x40f0e13687011c2e5dd827499ca65eb9c211a70e022698db764d9aa5
  | 5, 3 => 0x425ca934300a9c6a65abf465cba63880e13264ce1338f9ea41c4dbb6
  | 5, 4 => 0x3290d0e6b1219a3f09c8e825439c367099f2e9901c3900d9c7cf4724
  | 5, 5 => 0x94d0fc226e649b5870e174d2143b484c7292f1db1c1c70da78d1501c
  | 5, 6 => 0x745dcc641356274c717956a826280c3a2204f18e4b366cbc44d0d03f
  | 5, 7 => 0x2a4ccc438606d13808e1c4cfa8202a71bac9e54da02e809ca384ce4e
  | 5, 8 => 0x29393ea28385d3247470ad3464c9d2
  | 6, 0 => 0x4068e202aecd3bb081aa0ac8102065589a0af5aab23468e203881020
  | 6, 1 => 0x4071fd6ac4cd1a7672d954082d26404ce597e7103b4081d9a384d01c
  | 6, 2 => 0x276ce1a7f693564164e35ac4dd956471920406903f6a4c9937671015
  | 6, 3 => 0x395cd134d649bf7f58e20268195a7756ab51aa9935acede3f4171a93
  | 6, 4 => 0xb869f976ad591a3482b582672aa640d5fa040c8d564080e3f4c80e3c
  | 6, 5 => 0x4158e202e82cbf38eda9c2f60ba04081fb5384cabb7e80e1c6ac9e57
  | 6, 6 => 0x6b58d3540ecd3f404cd326b5ae1b4160e1a36ece353958bbf40c9a9c
  | 6, 7 => 0x2b56b669013406df9cb87101b407101b
  | 7, 0 => 0x264c993264c9932681020404c993
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 7 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 2 => checkCutEntry dom_57 roots_57 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 10 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 10 0 = true)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 59 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 59 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5_304 : ∀ i, 304 ≤ i → i < 316 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 304 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 316 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 z5_256) (range_split z5_272 (range_split z5_288 z5_304)))))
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 202 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 202 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 20 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 20 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 9 := S_59.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(5, 1), (17, 1), (5, 4), (36, 4), (13, 9), (25, 9), (13, 12), (44, 12), (17, 16), (48, 16), (21, 20), (52, 20), (25, 24), (25, 57), (29, 28), (29, 61), (36, 32), (48, 32), (37, 33), (49, 33), (44, 40), (45, 41), (44, 60), (45, 61), (48, 56), (49, 57), (52, 60), (53, 61)]
def r1sG : List Nat := [5, 17, 5, 36, 13, 25, 13, 44, 17, 48, 21, 52, 25, 25, 29, 29, 36, 48, 37, 49, 44, 45, 44, 45, 48, 49, 52, 53]
def r2sG : List Nat := [1, 1, 4, 4, 9, 9, 12, 12, 16, 16, 20, 20, 24, 57, 28, 61, 32, 32, 33, 33, 40, 41, 60, 61, 56, 57, 60, 61]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [32010877862145]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9445db61
  | 5, 0 => 0xd56418a1782e51cd30ead96714accdfe
  | 6, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0033003300330033cccc0000cccc0003300330033003300cccccccc00000003333303033333030cc000000cc000002222222222222222
  | 0, 1 => 0x33333333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x351705547085357065325405
  | 6, 0, 0 => 0x354705
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcf5ccddf0f0f0ff0aff220f0f0f0fff0a88fffffff000f020aacf577
  | 0, 1 => 0xf577
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcc0cccc00f0f0ffc0ff00ff0f0f0fffa000fc0ffccfc0f000aaca033
  | 0, 1 => 0x5fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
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
  | 5 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe335c3d3653667d8
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 7 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 7 := S_61.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(6, 2), (10, 2), (6, 4), (36, 4), (6, 22), (10, 8), (10, 26), (14, 12), (44, 12), (14, 30), (48, 16), (52, 20), (36, 32), (48, 32), (38, 34), (42, 34), (38, 54), (42, 40), (44, 40), (42, 58), (44, 60), (46, 62), (48, 50), (48, 56), (52, 54), (52, 60)]
def r1sG : List Nat := [6, 10, 6, 36, 6, 10, 10, 14, 44, 14, 48, 52, 36, 48, 38, 42, 38, 42, 44, 42, 44, 46, 48, 48, 52, 52]
def r2sG : List Nat := [2, 2, 4, 4, 22, 8, 26, 12, 12, 30, 16, 20, 32, 32, 34, 34, 54, 40, 40, 58, 60, 62, 50, 56, 54, 60]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [50775875256834]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 3 => 1
  | 4 => 14
  | 5 => 140
  | 6 => 136
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1d0e32c
  | 4, 0 => 0xfbc7d744dc6718cbc3555429a9c4bb439c2034bc8d6321b661e2da9a5bdbad184b54255a3df06d6333d72e352e0296dd155b117f0fc43a42
  | 5, 0 => 0x6b0cf6486722f1d762026a24611079bd5d3a2cd05a3862225815664757d447a156d595ca560bd9b9551c60bd533a4d3e52b17535513642ae4db9b7ba4cfad8264a72b86e49a6e9114969253b4802599047e53c9d47462960444b92d343ef2d024392812f41db6f35402dca5e3f6de0e93e3d75ea3dd6c8953c86dec53a0058e1373eeb6837233e3a33ee7aea2fc10c862e9ea4022daac2852c8c3e182a1beedf27cbf7972649f463255adc75231f3e0320ffb74d20c0e21220626ac7201d73552002585f1f1abb511f11741a1d601e151c94e3ed178ce15d16102f2d148b9f8e13e4b8ba113ecf0c0bee92b806ecb2d90645cc0503bbd9c802e40694006f9225
  | 5, 1 => 0xeabd5eb4e6c9518ce53ba0aaddaf1bacdc12233bd8f8300ed83ff2d5d63f7f27d60b7d9ed44c2001d34a8e6bd2377178d14c8f6dc851ded9c5ceb85ec59bb6ffc3abbc83c3468f22c3084dc6c00db739bf4752b5bef1b972bbefeec4bb0ebcb8baa3090db82c5684b79a767ab52a8bd6b2e562a0b03b73f2aface269ae3fc480ab4767f3ab20b1dda9d16a99a9bff5c6a8f54952a84e627ea45b4eef9f8e55379f84d1269c8306789c2034bc9a360ee098c8f2499683c91394f78bfa918212ed904dc3f48fbe66258bb3c991887786c982aed73f81aebae380216ceb7fca77357f5c6ceb7e14dcdc7cd5254877e3e08c7716e0c776d14245708851866e8d3004
  | 5, 2 => 0xfc5da3f2fb8c9b9bfab14da4f9620031f62527aff52675d8f1bd1982ede81514ed5d92dfecaa19e8ec915183eaf2c327
  | 6, 0 => 0x7d1800dc7b35d1fe79f8515f750a50b874685c7d73aa578071b7e6646d4e52e868cf341767ee39f26787a0be65007d2a6304fc685e0f38715cb7dc245a555809582b078f581a250b53802aa852d249214eddb08a4e0866dc4c93db9b4a70dfc04a5d770a4a2fc11a49b7308649310f4348395ed647fdffd5475bcaa845cf3fe94563143142a4d7b041add2ab3f2ed2b238eb2da836c831cd34f5143733f562683392251531c95a622deafb6129fd525229e206dc29186e542649f46324708675234829b52078518b1e20ac6f1babd2941943b97d17b655ee1712e7311543760312a146701278ecce0f9f7bc20f0569e00ba50fe50b12039906e69028039a4885
  | 6, 1 => 0xeff19a92ede81514ec69a0f4e3fe4f6be12916b5df8881bcdc5800a5dc4a21ccda3f6721da2d266bd7c1ea25d2f8d1add17d820cd0d7ae80cdf7e3e7ca8a74b7c6330426c5483f88c492eaf1c3c15dcbb9cd01b3b90b1695b563c73fb28a5633b26930b2afb786ceae4b683dadf05bd0ad97bf2fac1fffb2abd77041ab1d8c6baa73d0dcaa0f0842a9ad1fc7a962e3a7a786054fa540dc19a5132564a1bc92ada1bb194ca16944b89ec082bf9d54de909c669e1c9c0957f79b89bde99b50c2cb9aa9dbf79aa2ba4a99c463d298dde2e098029d5f93dd575c93787a548ede7ff18ac78e468a016f898753057387012e048634cdb6862d93e382aa11c282a93d6d
  | 6, 2 => 0xfed03edbfd38dddbf67be79df66b0519f65de482f4d5c5ecf33de235f124f1da
  | 7, 0 => 0xfd6d7d12ef945754d1229a47c872f5e8b88e7d9fb0c2758fa4e5cfaca21300479e7b792b9c08994085d3f3cd7d2307bf4a8681084a759e841a3d9d9115a3a32e096e60aa01faf53b
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaab5554000000015556a802a802a802a80505050505050505088888888888888895555515111111112aaa80002aaa80005544554055445540
  | 0, 1 => 0x8888222288882223555400015554444622222222aaaaaaa8000050511111515aaaaa0a0000000011111110111111100888888888888888d555505044444040
  | 0, 2 => 0xaaaaa0a0aaaaa0a04444444400000002222222208888888d50055005511551188888080888880800154015401540156a802a80220022005555555500000000
  | 0, 3 => 0xaaaaaaab5555515155555152aaaaaa82aaaaaa8000000005555505000000000222222220000141400001416aaaaaaaa22222225050505051515151
  | 0, 4 => 0x88888888000000015555555400011112aaaaa2a000000005555000044440000aaaaaaaaaaaaa0a15554000000000000000000000002aaad500551155005511
  | 0, 5 => 0x2222000022220154015401100110080828280808282d555555555550000aaaaa0a0a8a8a0a11110000155555556aaaaaaa80000282d500440055004400
  | 0, 6 => 0xaaaa000088880000000111111112a2a28282a2a28280000050505050505aaaa8888aaaa88895555414141414142aaaaaaaaaaaa2224444000044440000
  | 0, 7 => 0xaa88aa00aa88aa0000001415555555540002aaa8888aaaad555555544444040aaaaaaaa888800015554000155100000008802a8008802ac444444455554444
  | 0, 8 => 0xaa00aa00aa008800000000004445555402a8022002a8022555500005555555500000000aaaa00015401540155555402a802a002a802a005151505051515050
  | 0, 9 => 0xaaaaaaaaaaaaaa015511551155115512aaaaaaaaaa22aa25555444400000000aaaaaaaaaa00aa00000001540000015682828282aaaa8285555555000000000
  | 0, 10 => 0x22002200220023551155100000000000022220000222200005555000000000000000000aa00ab5401540155555556aaaaa80000000005555550055555500
  | 0, 11 => 0x2aaaaa802a802a805555554455555544aa88aa88aa00aa0155551111555400008888000088880005555444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80803
  | 4, 0, 0 => 0x21421541c50203404042934100419241004283410048834201420f4160400341c1420d4021418c4160428a410042894101418740c142034
  | 5, 0, 0 => 0x3a2c08506a64705080d4b810a0ce28b021419350214c0336a04884066d480e0a101a902e1448752e2c2830ea042092c494c810a601a90021449a5160428334a64b81220d48010a601a9702144965
  | 5, 0, 1 => 0x32042841aa41205082540840648da8e0a1019b52e141873ea8c5810a0d4b8b02144aa20a101a15200500406a04284066d480412483a97021419b5021419a3ea64284121d481e02149a992e041925
  | 5, 0, 2 => 0x320540406a4008406b94c9702153a9002141ad5021420d36a5c085127d56220a104a9956902835021420354aa408506694ca40a104a84064839f5205c0a806a64091089d5305080c3aa52e042835
  | 5, 0, 3 => 0x32142036ea1420d061d4805080dba810a106b65021422736a640844e4940841248fa90640419252005a8324a4008506d159810a10b2996404283532042035ca90284067d58a40a101a900a1182f5
  | 5, 0, 4 => 0x205c1920ea4009108254c970a0c3a9010042835200419234a65d05080d4c91080c3a810a106895021019624a640850669428412583a9002101b9520442030ea04284707d598508c0fa9702141965
  | 5, 0, 5 => 0x32ac08506a64ba40a0d4091080cfa9710042835205c08924a5c58106494c9702144a99484420350a1018736a64203241d400802141a3c2e042835320488412a41211080d5d81080c929910042835
  | 5, 0, 6 => 0xa104873ea4008580254b810648faac441019252004a0406a90284066d4ca4080c92990214216520a02030ea04284126d40bf080cfa9902104925209020324a40b810a294b810a0df2990a101bd5
  | 5, 0, 7 => 0x2e0428d06a0428407194ca40a113a9002101c5520c808512a04a04066d481702001aa92e042835881420386a06104067d480150104a906611812566042841aa64094080d4c85089c3a902e060835
  | 5, 0, 8 => 0x2164833ea0420d0649481702441a9066a0230564042833ea042b5067d641702141a810a10683502a02033ea08b810a0d4c818e101a85080cb075
  | 6, 0, 0 => 0x64084064948010a101ca620142030e7d8c810a1019b68804284067d80100a1048750040b81064948330a1018762004284066d80192e0428353240084064996100214209600400bf080d4801080d81260064091080d40010a104965
  | 6, 0, 1 => 0x9e40085080da590021420962138284061da690021420363240085089d88010a1049f6592c085080d88010a1048762130085080d8005080c39f520cc0850825a5900a10187602142033f0d96010a1019f60004284066d48010a101af6
  | 6, 0, 2 => 0x200420312498801441019263205105080d88017e1420362144085080d8085080c39f60064085089d40010a1049f52140284061d8010640428352078b810a0d80100215a8359a64085080d99810a1019f6205c0850625885003382036
  | 6, 0, 3 => 0xa004284067d8c900a1018765840b810a0d8010021419a50338284067d9d90021420360004284065948440214203620142034e1d88010a101d462004284074d80d20a1019f62140085082588010a1019669604284067d88019c142096
  | 6, 0, 4 => 0x5c5810a0d4c9048142036205c085064d8817660428362006b05080d8c90021420960040203241d40190a101875584008406498805080c3d5600ec085080d481716042836021420d067d961902142036205c085066980102e141875
  | 6, 0, 5 => 0x6264085080d91902e04283620cc08406498085080d81f60064085082540104814203532cc085080d88010a104d96205c085067d9890021420365841105080d8858021420362074b810a0d88010a101d7602142034e7d80102e042895
  | 6, 0, 6 => 0x4203247d481703382836004198508c14805080c48769664085080d8801a4142036005c085067d4801080c91f600b1105080d4801080c90760065205080d4c810a1019f69640b810a0d80100210492520cc0ce0a118c810a101876
  | 6, 0, 7 => 0x2004284125980010a106835205c085069d885c0214203620142030f518801b614203620051050825885a0214203620042841a0d8cd00214203602142033ed98833021422763206705080d883302a020362140b810a0d8c8148142036
  | 6, 0, 8 => 0x3240b810a0d8801080d39260214203127d80a20a1019f65840284061d88010a101a163240091080d885d02142036
  | 7, 0, 0 => 0x2140085080d88019c1420360004284067d6590021420362004284067d88010a101876004008508254833021420360040284061d56100214203620042840625880144142036004008406494019021420350040b810a0d4c9002142036
  | 7, 0, 1 => 0x200428406c188010a101a76
  | 8, 0, 0 => 0x1002142035
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff4fffc02ef70fa0f8b355b9d0af0bdffffffff00b0003fc3f7
  | 0, 1 => 0x504423c02c000af0bdc0a8062fd5f4202bc2f7f50f423f57f9d
  | 0, 2 => 0xfd5fe77d43d080af00003e83e20850a57c17c1d0fa0f8bfffd08
  | 0, 3 => 0xbdfffffffffffffc00029500000000a8062fffffff355b9d
  | 0, 4 => 0xaf0003ffffffffff423c02c00ffffe77c02c000000bdc3e93ea
  | 0, 5 => 0x504423c17c1d32a918bfffd08fd5fe740002f7ffff5a82a82e2
  | 0, 6 => 0xff4ffc0002f7cd56e740a8062fafbbdff57f9dffffffc000000
  | 0, 7 => 0xfa0f880a82f70ff4fffffff9dffff423c02c00f05f0742bc2f7
  | 0, 8 => 0xfa0f880002f7f05b057c02ef700000003e83e20fa0f8bf57f9d
  | 0, 9 => 0xfffffa83fc3f7fffffffebec00fffffa801501dcd56e77fffd08
  | 0, 10 => 0xf00f0203fc1000af0bdc3fd10800000543e83f7ffab403feafe2
  | 0, 11 => 0xffabf8bffeff70ff0f8bebec00f00b003ebeef7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1bc6bff901afaf80f83310b9c5a7094ff9c253fe43943ff03f0
  | 0, 1 => 0x5bccff3f90ffc5a73ffc06fdaffe40001690250a58f6b3f90250
  | 0, 2 => 0xfe43f729630005a736b2be0fec5a4094141fc1faf80903fff000
  | 0, 3 => 0x3ffff9cfdfffc3ff0000fdc00036b006f023fffc94f310fbc
  | 0, 4 => 0x5a70003fff003fe70003f90250fffff73f9000000006bebe33ec
  | 0, 5 => 0x18c6b141f01321bd08ffffe50fe42f71690ffffffc08eb80240
  | 0, 6 => 0x1bc00c000253de42f7006f463fe7394ff90b9cffff94d690250
  | 0, 7 => 0xffc0fc006ffff01bf6bffff250fffc943f90250003f03d69ce53
  | 0, 8 => 0xaf80900000daf507304ff90fff0003942be0ff0ae00f03b10f9c
  | 0, 9 => 0xfffffc3ffc3f3fffcfcff9c000fffcf8000f00fcc43f73ff0000
  | 0, 10 => 0xf033ffc000003000c06f000000307ebe0fffffc0003ff0ff0
  | 0, 11 => 0xffc0f83ffcff3fff0f83f9ce50a403003f9c253
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 94 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 94 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 94 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 94 then wireAt i else 0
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
  | 4 => 10
  | 5 => 143
  | 6 => 208
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc74370ecc625397dbae180d7ad3156939e7fe74a80a04cf66196503e51a307483f1f5c7134c7f9cb
  | 5, 0 => 0x7859f50d745954d173d922c771b7e6646ada092a6ace96a36936b51668cfb52862c562406125490b5fb335c95271bcbb523b9b675137034b50c704b64efb8ecc4addc65748b25dcc482203a6472af0e945c405df441a6d9f4418636942876d8041d33a33412a0b7c40e74bdf3f4cd95a3ae4a0de381f7f5837e0ff3436152b56347fa9933331ed5e31cca9f4300ad86e2b70de0b29737ac123e5638d233f3a9822df529f1ffaca821c726b991a9d64a71a3d9d9119d4c67b19356794179b99f915a3a32e1580eb5614af9c09143eac4b117fa3d50e910dd50e4a447e0c99170a0ba50fe50a97b53a096e60aa087a5985039a488501b1090d012ae32a008de236
  | 5, 1 => 0xdb137164d7a932b2d78304f5d530cd1bce5bb87ccd9d7715cc89291ccc76b31eca01e179c97c06cac8e3b985c7ef2eb9c5e4dab7c5df3041c46aab2ec39ee3ccc36a9dddc2dc527dc26bec06c1683491bfda87cfbe0771bab9af9833b8be93c6b88e7d9fb5ae107cb448b408b0476fefb0455725af3e7a52ae4b683dad3cfa50ace1ede3a9ded1d8a8f08073a8376dffa5720ecfa540dc19a535385ca378ee42a29ed881a21625b9a02ca69f9ec70d259e7b792b9d8772069bd9759399944c5d934d38a792cee96f915af3949070b0a28e6c59458e3222178bd402898a7a732e8753057385d3f3cd84dfeca884284f138331f0357a2764117924051078a42ebf
  | 5, 2 => 0xfb3a006cfa927145f9ab0571f22f7448efffdac2ef098a3eee452d7beb817ed4e92639b5e7bec0efe7033ddae414e5ede386c55fdf4c3c50db6b3c67
  | 6, 0 => 0x48e9f6c24853ddc147ea9db4474ae82445093d404236b40841c788de41782dc641682c4a3f087e6b3ea55e613b0dd7453a05754b389af75a381f7f5836fc7e4e364db4603330c951326283eb2d4f1bbe2bcc839029c2915f29a42bec28d6cd9d27dd5e9b26d2e27b244abdba2343643822dd9ca4226651e7209953101f7c0f2b1f0af8121d8d4edb1bb7aea91b5608241ac18adc19b565d918c456a21355d8d1133c174a11b6feb810c692c6106662df0fda308c0fcbd32f0eb8ffbf0df60a700de22c090d603d620c99170a0b5e997d0b31d8cc0b281df309f713720838bf6e06c622540678093605ae739b04ef2b3004e11b64040787cf022c27f100ec874e
  | 6, 1 => 0x99ffdb2c99f2e1fe988dc7ea9560467f9409aec99373b4d791ff3365915cd8778f4fdf338f166cc68d99ad0a8c26b56e8c218fa68be7ff488b03fdee8a64414d8973a60388956586880c489486b9d330861b12ef8176b9757e2efec97deca0477db42a847b62296b7b4d420b7aa9ae6b78276b7b7800731176a859d5725c7890709df2ce6db4f8616d738d916a7562f168e55670683d438265eb53236505540262a5bcad616ad6cd5e5d17965e40206d5dce554d5c4358d95afa388459fb86ad586bdc585520dbb954687809545e8bd253910d2c528e11454e13c9644d54d3a94ce1e6e64cdf4d914c8498174bd84eaf4aa6d13a4a8681084a7d49104968b5bc
  | 6, 2 => 0xf115197ff10dfa6eed2bffb1ead57825ea4e3e79e797c824e718df22e707fc9ee5223ad3e36f554fe276f2b0e106bd8ae0d1f76be02c2911dec720cede47286ddaa5b390d88a11b3d86d9421d6177c6fd54d5e5cd4191629d3df5d00d0c273b1cfaf19ffcea83d2cccad6bd0c79a7315c62e3ea9c5cda1a8c3b07b47c30078b2c2a3927fc28d1a22c17fe893bee4a295bea2891abe66fc16bcda4e93bc7c23c6bb3a59e8b9d7929eb89ae6efb81aee53b6cffbabb6ae9b28b29a675cb2360148b0f3a845afa55062af9bf0daae1cb33dad39bea2ac1b3a35a5170262a4e5cfaca48f84a6a292d48aa2130047a02e17639f91547c9ee849e79e8d53559e144f3c
  | 6, 3 => 0xfeb5ff2afddc0404fd4f6edffd433cf2fc7975edfc7971e2fafa2682fa9491ecfa42c6b2f89ee378f70f6671f64e657ff5584717f4d7710ff34d38eef2756c0e
  | 7, 0 => 0xf9219bcdf438b0cee96adfeab9f5ec8ea92b75248159b529616ad6cd5f32b75e3ee011902957f7c720b8053b1a38d81412ad22850c99170a02274ca8
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x40310000000038408008298240000000c11020018201100000c13008000000014200000180a2000018205100000d1200800000000420400424c1200000004288100006038800000918240000000000020018203100000000284080000000000003400220000000000008000000000caa0918260109420c1300a41820318005908304c02108218260148414c13000018264100540c1018c02906080460000420c1200
  | 1 => 0x180200000008510000000400800000031440000000042000000081100000006488000000104400000001c20000000061000000060880000003204000062982400003040e200000a24010000104304800000101c400000440e200000140710000081200800000101440000324c8200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2481c61440c2040
  | 5, 0 => 0x6503985ca59550a4d148d2cf44b2d02cf30d2ce34a30a2ca
  | 5, 1 => 0x29574c8cd41e4a22832d086001f79d61c6cb01768b29928e
  | 5, 2 => 0xa0b2a700a2a600a30b94b6c02db4157937242e328a5d728a
  | 5, 3 => 0x2cb35e8cb61084035770a2cb29128a3c04e98d084a34a000
  | 5, 4 => 0x2640a98a29971a2e58d04ea
  | 6, 0 => 0x293acbaef65054d2ca2acad035e36eaedadeb0bacd350acd
  | 6, 1 => 0x64aaca40d2ed40a6712f066c2d9ade2dc40eb0db2b4192cb
  | 6, 2 => 0x2f439c42bb6e66c2932d0ab32edb192d0732c0bb31ab1c4a
  | 6, 3 => 0xcce2adc596502f22f5b59c5c2d029554b4ca419c4b2cd299
  | 6, 4 => 0x29028db5040dc6dc59b1056bc8b42dbf1b6dc5965ed0aad0
  | 6, 5 => 0xc5342d2cdc6a2904102ad413390650b71bb134a7acb4a2ab
  | 6, 6 => 0x41035c2f540e28bb2b35056b
  | 7, 0 => 0xd40d34d41034d35034d34d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 7 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 2 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 3 => checkCutEntry dom_46 roots_46 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 0 = true)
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
private theorem z5_128 : ∀ i, 128 ≤ i → i < 140 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 128 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 140 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128))))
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 136 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 9 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(5, 1), (17, 1), (6, 2), (10, 2), (7, 3), (11, 3), (5, 4), (6, 4), (36, 4), (6, 22), (7, 23), (10, 8), (11, 9), (13, 9), (25, 9), (10, 26), (11, 27), (13, 12), (14, 12), (44, 12), (14, 30), (15, 31), (17, 16), (48, 16), (17, 19), (21, 20), (52, 20), (21, 23), (25, 24), (25, 27), (25, 57), (29, 28), (29, 31), (29, 61), (36, 32), (48, 32), (37, 33), (49, 33), (38, 34), (42, 34), (39, 35), (43, 35), (38, 54), (39, 55), (42, 40), (44, 40), (43, 41), (45, 41), (42, 58), (43, 59), (44, 60), (45, 61), (46, 62), (47, 63), (48, 50), (48, 56), (49, 51), (49, 57), (52, 54), (52, 60), (53, 55), (53, 61)]
def r1sG : List Nat := [5, 17, 6, 10, 7, 11, 5, 6, 36, 6, 7, 10, 11, 13, 25, 10, 11, 13, 14, 44, 14, 15, 17, 48, 17, 21, 52, 21, 25, 25, 25, 29, 29, 29, 36, 48, 37, 49, 38, 42, 39, 43, 38, 39, 42, 44, 43, 45, 42, 43, 44, 45, 46, 47, 48, 48, 49, 49, 52, 52, 53, 53]
def r2sG : List Nat := [1, 1, 2, 2, 3, 3, 4, 4, 4, 22, 23, 8, 9, 9, 9, 26, 27, 12, 12, 12, 30, 31, 16, 16, 19, 20, 20, 23, 24, 27, 57, 28, 31, 61, 32, 32, 33, 33, 34, 34, 35, 35, 54, 55, 40, 40, 41, 41, 58, 59, 60, 61, 62, 63, 50, 56, 51, 57, 54, 60, 55, 61]
def mpG : Nat := 0x3fffffffffffffff
def pool6G : List Nat := [51879698563329]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 23
  | 5 => 176
  | 6 => 1109
  | 7 => 1054
  | 8 => 222
  | 9 => 20
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfdde8128fae24e21efe7d6a2eafff8b2e9a7e43cc53a2257b631068baf26d080a81817d59859910591f6420f866dad807f33debc567abbbc4c9ad2284156b4a238b4273f349d80dc2959635622471cd62241e8f90332e9dc01ec842c
  | 5, 0 => 0x58675ba154de7ac754857bef5379cb8351085cef50b9b3414ff69cd74db5bd9a4d49cd014bab59934b0ca4174ae323af4ac0c8474a4435f349aafa96475a34fe4505ffaf42e6e29c40a7f92b3f9eec9a39994080393c3f5c38b4273f3789ecc235f7e1ab357789cb352a625a326f00d131d3692230051d0d2fae38a12e6bd1e02d08ae632c2557c72a30c67c27c422ab2546a7ce22f2369320c6c17d20b07dd71f9dc5ef1f70ba5d1f6437f41f4b42401e1790ff1dfa905f1cafad6d1b851f161a71af8518b2730d186c966818557f491801864715d7a98e1589d1951526fb7a13c1873a134295b61149c0890e4bcb260dec72ac0a8162880a7cae0f03002d00
  | 5, 1 => 0xbc758fbcbb833a07bb715fe1baccb443ba33dc63b8056d54b7ffacb7b54bfe73b43ca05bb173e2daa9e8cdb8a774ee85a4210145a1943b5c9fc7a4099f8e160e9ef7c6fd9eaa004699e4dfec99a7360697c4626d95c23fca958aff42927f506d91a3b172917ab9638f8628188f4c4a548c6376cc8870f10386d2b5e8856e2cc5821a707981b6a08881a54b0c802de0607f02d8067e2dbfae7e2718977da8184b7d5558c87b53519278b09956788e1a34787e36b87844a8bd749c0c6072fd58f36fcb3cc06ddb9c206c18e8946b1fb5956596e47b657f961f633e0022616d4a3f60e2add160253e165e15aae15cb509c55b3d60265ae96dc65a1ac21b58aa1655
  | 5, 2 => 0xfff03d70feb9f111fe094810fc3c1506faeb97bbf7f75ad7f78b5b38f6ab14f4f5475743f4695c38efc3fb3aed5aa38dec9b2647ec8ff95feb6451a5eb4993afe9071885e7aee4cbe639393fe45598fae41f3a95e0b8cfb7dec5f845db52b5fdd9351170d54b66e6d51813c1d4c13dd2d2ec8267d25f49ead22658c5d1323b09d0149746cbddc9bccbb03938cb0edf09caec4617ca6a4f53c8c53e0fc8223fd1c7aab40dc4e3cb8fc452e5e1c400265ec2b93132be59643abe348424bd8944e2
  | 6, 0 => 0xf352e710f2a038c0efd143c0eae838d0eab5b880e9ccb0f0e73f8ae0db3f74d0d89bcea0d64cb890d5005160d213aee0d16f2fb0d05d1750cdd967e0c3615870bedeea60b599ba20af8935e099f2284094afe1a086ae8f60841660e084020ae081b4ae107a503ff074337dc0729e392071fcde0071278e006a12dde069eff6b05e1c8c105b1800d0588c9340575d8280559aaa7053bcdbb048319750429e3cf03ea6a1203e577990380958e0317174603002d000297650b028efeb8027b87e4027590920264a1680240afe901b820d701a28a18019b9df00112210f010d91590105604000e2a47500dbbaa600c2edbc007827c300712143006244bc001ac7a3
  | 6, 1 => 0x1f3f7c2e1eff3f8f1ed923481ed2022c1e79d83f1e734c4d1e44de0a1dfc53041d11b6e41d066d371cf650dc1ce634531cdca7c61cc717041caa97381ca59fd11c7cbe671c72df961c5b3cc41b88be5b1b7fd8db1b7381661b2195711b0d3e9a1a980c0a1a437c171a1291f219fc6ffa19d78b7e197a684719552f41194ab42d192d40d61926811619159ec01914751418eaad3c18a5ef421797f0d617130525168a6c9c16261d13160f908115bd3c38155c002a153a0472139e254a1392e491136a219c1367f7ad135a696813574f6a11dbf4911191a90311619c86115594e6110cf5f9110c790110ae414110706c411044220f103cb9130ffce6d90fa12f25
  | 6, 2 => 0x2c0802472bcc1b432b6032232afdbaf02a8b227c2a7143d72a622b8e29ccf36f299824b22952f87e294d1a6428d8a76c28cd7a8428b689b02865c7a5284533b4280fc4af280c138727cfc99227883bdb2774ac3927652d8526fbd8cf262f6a0f262378822604d49e25912cb5258965e725878c2d25253c1c250b0baf24f8fca424e2d52224e05bda24d0b90624cb68d5246dd4b62469bb8524560bbb2438b6a3241043722402d8e523f1b2e023b94fe323819841236904d8235c26cc234649192339a13d22e0f60622d5a26e22844c9c22823a112276ba6422725c462254716e21fded1221c96edb210750c320b265e52063e7ec20232dbf202215df1fe2f415
  | 6, 3 => 0x3a5acb2a3a331fe03a203a3939ed189d395839453933ab5938d377a13832afa3382c477938128f1a380cdf653807be1f37b385c0377c4b013765af12376337dd3736c26337243ccb37077a4236e3b7e6366d1a4d360e506b35c5ed0f35ba7bb235b5c74c358d181c35561c6134e981cb34846e7a34786f8d343194f033c8dc5d338ebe3a3338585431f36a0931d369223199db273184d868314a630a311d8ece30aff11c30a6dd5d3078efa83051f2783025fb2a2fcfe3872f5e38e52f3d35c82f1e7d5a2f06718a2eff5d632e8946602e6d2f9c2e47146f2de82a4b2dc018b62d5c7bd22d1642b12d0de3192d0264e72cc250912c85a2af2c316ae32c108779
  | 6, 4 => 0x4a4282984a1d7c6e49608034494ee6f54916e92b48b7e67a48b548394897385e4850bd92484a8b96483270da47eb6a7f47b64658472112ce46cd271e46b6e8284697fce74673858b465cc7e5461c712d461ad1514545c055452643494510dd774462d04344424cff442f60c744297c2944281c9243f0876743dafc6a439d2c9f4396ec3343313aff42f7096f42f658a642b1ec7042adfd3f42aa58cc427a44e141e38c1d41ded720415b738f4120f8cf40fc426a40e72cb1405de2653fdf450d3f8a94b03f403ea23eb363943e293c333df7c99c3df270913db063bb3da3dfe23d20a81c3cb6c2103c3b82ae3c1d799e3b3bdce83b2a8fba3aef10683a835f67
  | 6, 5 => 0x5b3b094a5ab50d465a7db39f5a3811845998501559493148591b287658af3e4f58a40055589bc2af57c91193572cd82f5705210456e8237b56bd1db655cf831c5539288f5500b2d454ff981954f291ea54eff43254eaae1354db8b745493006e544754d7544072e054180e8d5410e60353e5f25353b77f6f536efaf452152ab352083edd51fe82d451d48fcd5172b5c7513231cc511afbf2504fbf7e503ee100500071824fff085f4fd2f0674fc3ee404f8016db4ee49ee74ec95bb04e9c2ab64e6aba234e0d4b9c4df678634dab44c74da8cb604d17cba04d0bdfc64cab098b4c862c7b4c73adc54c1bd44d4c1a197a4bb5050e4b9ff38d4b5105aa4afc35c8
  | 6, 6 => 0x69462f886939d54068d6f07e688d7dce688874bf684d89c868159f3a67ecc6a767d0e3a76771385a6754697766f32e1466edd0ee65d3e67e65baacf9658ed091653af7cf6504465164fcd49b64b228f8647a56056470d2ca646823a96430e5ad640e0ab963ce535d639445466385f8d3633e002263278bfd62ae545b62868e7f6285c4ba6249c1f56249432c623a4b40622b1c9561bc8978616f7140615f295860cfb9ed600a545b5ffe8fcd5fd5dfd95fcc1ec65fb2b9005f0dbe8e5edbe11e5eabf44e5e2da96a5e181f475cee32a75cedfefc5cd140445c49a1905c47e13a5c2eb1445ba1b9195b8a315c5b77d5d45b7561e45b617f6f5b4b89a85b4308aa
  | 6, 7 => 0x7a4ae74b79afa7a879766bee79595971794458b57922830678a42cae788fb55d7844fa85783bd4b2782415f177dfb05877ca09b777b994117704037876adc76576aaf68276a3756076995fa07682ce6076515dcd75feb9f575d6c1a575a0fcc27505ca2874f036e374ba95c77497700d7400bd2473f22cab7364daac7337a95472dce0c3726a27b3725b3311718b77237167e37f70c689507047aefd704175f1702f332b7020915d6f7352346f2457e56ef0014a6dd46dda6dabdd1c6d5fa0bb6d55000f6cf7a29f6cc7db5a6c9140686c8b45256c886e976c355d296b897d676b862f1c6ae384396a10d7266a0d98176a06f46269d9f24a69cce06269aa2b05
  | 6, 8 => 0x874a253c873a772b870ce97986e1fc95868f8f6886699dd18665b59d865ba33085b632cc85788f5b856471be8532fc26850b6d0984e74628848a89f6842e84e483e50f3483c53782839a3fa68397b6238351b4a082f5f1008268d62f824bb27881f8a72081c0946d81a39f628122fb7380f4013080dfd71f807f6949807e9e5480551d02804b91e17ffb67bb7fed6da67f46a6f47f03e94b7eee69037eb261b67e69d6b07e5709877e3de88f7e0b78b97df6b2f77dcd414d7d60ed2a7d6016787d5558c87ce57a507cb38ef27ca540a67c71ba027c1482d37bdfce387bdc6dbf7b62aada7b1f08e77b0eabae7af2179e7ac43b127abec9fc7ab868457a8545fa
  | 6, 9 => 0x94a4dcc6948155ab947a94ad9445e7a5941c00d393edd27993c9b6ec93afdeaa93a5c8f89398a7fa9389150a9387bb95936d6a4792e883ed926ba44d923185c192267f9e912078ea9100976890ed502e90cec23a9089ac4d9018cc008fe439838f358b678eb61c958eaa24fc8e9638158e9313fc8e90e3948e47f3918e40dc768e2f05798e2e09088e22dc208de540268d689f8d8d58d5cf8d372efa8ced14e18cd7dc668cc59ee78ca493d88c97104d8c88f5dc8bd110df8b7b8b2f8ae68e518ad3dad28a95b1298a6d32298a606d4b8a472eee89f33ebf89c0c6f789874e26894246bd8932634189260a3f888f02d98889a4b68856e62387e8dab887cc1c00
  | 6, 10 => 0xa21594fca1edd640a1bd1744a1937619a187b579a12afc5fa126b72aa11636cca10c96baa101b766a05385b9a04f608ba02b9e2f9fd9b23a9fb9b3129f9deef29f9758f19f6d9de89f36d2469e63cdea9df5dc259de55d9f9daacb649d202ef69d08e75c9ce5677c9c84f47c9c8179839c62bf3b9c0552589bffb75d9bb744e29b8e6e089b6d8c209b1b4eab9b0b28e89aeeb1219ade39dc9ad6b7fd9a6e2df09a21067f99ff219e99ecd9d599233296991e3df9987c7ec89850f8709828199b981cc01e97f27e5b97b5c4cf9793d45d978962e1977c407896e1277496da3a0496a8c2ea967d664796584340960552b895a4f0c094f8e30594ba19ce94b503a2
  | 6, 11 => 0xb2c1a8b1b21336fab08cf5bab03ee8f2b00d48f8af8cc429af60f545af3ada18af0deac8aef8575eae50417bae30d618adf0ccbcade008e2adbbfc3dada3a54bad40cc1bad3b22cfaca65b6bac95675fac6684b8abc4f020ab9ad4cfaaf74acaaa9b21f1a9d08b67a9c70650a9a73817a9946846a92ceb8ba91219d2a9074681a904bdd2a902b97fa8f18eb3a8daa4daa8a45f09a7faa37aa7f62f17a7d1fdffa73a56daa717161da713fe7aa6d50cada6afd5f7a6459e27a60a427da5e3a278a5b34401a5aa0ec5a586aeb4a53ed44ea52c1265a4e8ec10a3fb267da3f64e25a397503ba3910430a37e9dcfa36d10e0a29d26b3a28c5e70a2666f85a24bd05a
  | 6, 12 => 0xc098a4c7c0986a46c08d0944c06c818ac034044bbfec7e5bbf8d7320bf26eb29bee50fd6be84e218be8379a9be32945cbdf23c03bdaed10ebd8b946abd5dfff4bce783c6bcb8bbf6bcabf642bc93d75abc86b4f1bc2c8b4fbc049246bbb1ef27bb8c6ca2bb2a32bebaf0d05abae8d9ebbacc42f9bab76f3bba9cfa41ba9697f5ba506963b9e8620ab9bf781bb9b17d7ab977f09bb942cf4db93bb832b926754cb8fb83c8b8ebc319b8a03c6cb834399fb8182f8bb7bc5548b7bc51e7b7b28a9ab790d2b7b71c01a3b63b1614b62bf158b61ca373b5ce12c4b594429cb5687ae6b55d9105b55469fbb5285203b4ee1a7bb4c201a3b48229e2b441f038b3870a9e
  | 6, 13 => 0xcf0d90c3ceff62a6ce9b9124ce70a036ce395c9ece2c521ace1dc8c9cde69a33cdb7b70fcda7723ecd8a63abcd2179cfcccddf1cccaf9bd2cc44cb53cb9213becb7df3e5cb22681ccb114217ca83ca5dca4b65bdca164876c9c91bbec9c59eabc9a8b9cdc9995479c991eb7dc92e4436c9248cd5c923b4f9c90fa3f4c9059af6c853c2fdc81ed7dcc803b5f7c7dbf01bc6f04c88c6be0c69c63c32c3c63570d8c612c124c5e49f09c593066cc53e0a9fc53612a8c52b28dec51be23bc4aece0cc3bd291ec3926ecdc356e87cc33a0b38c2f454eec2d04d2dc2bd78e4c2ba6313c2906bc9c28a9bcec1ba3796c1abb2ecc1abadeac1a4ab1cc0f71ab5c0cd3770
  | 6, 14 => 0xde03471dddfef275dd798156dd6f01dfdd66df52dd1704d1dd0ef5addca70c8fdc8b40d8dc8627fbdc836879dc32dd9edbcb9733db8b5d89db2c2341daadf370da5a0c3fd9fbaa63d9c047e8d9aaaeb3d99f705ed98eedd0d96877a6d911b05ad8dc88fed89e8107d869f241d84b9fbfd83d1e05d82717bdd8258c9cd807842dd7046546d6ebe982d5ffc9a2d58ad93cd4f8e670d4d50b45d4c66fbad4bb3111d49b82d6d4931640d48103e5d47c0b09d45da3ebd3e7c5cbd3b6a317d3aa9ce7d39f3ac5d3817879d37c527ed3410ddbd239df1ed20eda36d1faa214d1aab1b3d14079e3d0a4ea81d0225c70d01e5c9fcfcd217acf64d69ccf627ba8cf2f53e6
  | 6, 15 => 0xecf85432ecdc3e55ec9f86d8ec904f73ec79999fec613a66ec339ffaebb7b1d0eba3ccc8eb61dc36ea702aeae9e8844ce9dfeb92e9b092ede9ae5719e8ed17bfe8e62ca1e8447fb1e7e01d2de7d32205e7c6ce44e73f015de71e4c29e6d5e531e6c4b7dee65fa372e65ab92ae5cd85aae5bd2872e5869d4de58504a1e574a036e45d79c5e3f1c5ede3ceae13e3abf215e356a604e33d08d5e2f7f25ee2a43c2fe283b555e263c512e248f9b0e23adbece213ae44e1a61bc5e1927264e1895d0de177c582e13fc970e131cf5be10a630ee0f6456de0cf0093e0c70f91e096e11be05e826ae0484b00e001ce13dfd05433dfb5ff33df35d068df02a54ddedc68d7
  | 6, 16 => 0xfbada4dcfb8ab8c4fb6ccf39fb6c6207fb5fa56ffb4f363ffae8a816fac7fd36fac0e49dfa8e8a2bfa807e3dfa5d5764fa1d1dbafa102ff3f9fa3e62f9f6a795f9689b6ef92fd154f8ee0996f8d7410ff8a879e7f88becf2f84e0eb1f817430ff8093cbaf79af572f761950af75382ccf6f27f9ef6715d88f6200048f598718df560af66f54d11f3f450ecc4f442ee79f42b6efdf40b2a47f3eb99b1f3cf21eaf39729bff34e9eb9f3017748f2ee72eaf2db7f06f2323363f22d3e02f1cab197f1c86d82f1afbf68f17ff823f0bf4b98f07a2180f040bab7efe3c6f3efe366baefd775b1ef3b6d82ee7f8c8bee48b6bbee48389eed566d81ed3e3c54ed1c5123
  | 6, 17 => 0xffe63994ffc38f8cff9046c0ff70850eff65199eff5cc75cfeb8f332fdfde2c1fded9a48fdd29ec8fdc5df62fda65a0cfd977f69fd47dff7fd300115fcec1e9dfcad1364fc822680fc085e9bfbfe2486fbcaf047
  | 7, 0 => 0xe8e5af90e86cb510e2423290dfb61f70de832d80d8893c70cfdf2310cea84240c9543c40c3ee54d0c0aa29f0bee4add0bd00f4f0b96c5060b88668f0b79ecc50afb2ef60ae83f7f0ae4e73e0a69d33f0a5db90d0a200d4a0979da59096b8045092822d108ecf24a08c98cc6086f7c07083381a508262b4007fc058607bfec8d078dcce8078c5152072330e406f987aa06972912066112300613f4820584e5c6056a634705511f5704defdab04ddb57304af72d1046b341a0467551603ddc97903be3ec003b92f8603a0a63e032dcdad0311c44902e65fec02196a2601ff8b8101dfe0b30106332200ed4cdb00e2a47500b133e20068a677002526510008aa45
  | 7, 1 => 0x1de93ccb1ddc6ac51dbff0491da5331f1cd557ac1ca1fc5c1c8ac7931c7cbe671c6f91161bd24d9b1bb6643c1b8240731b804eff1b63eb3c1b22957d1adf59931abeba701ab45bc219729319194c76d219324a891923b1bc18f5929718db83ad18a4e1201862f0f817fec14d1782dbd41771cfa61733df8316f8a2b716dd8a68169fdec216701981165a0db715822a4d1542379b14dc022c14cd083e14c333c714a6a65a14a0bc12149a449b14903bb4142eee8913f93ccf13a5a317133c5d6213115dd912661cc6122391de12238fbb11f932bf11e4d9b011b319ac117b604711366795112ec5f510a15c8c1082e40b0fcc143d0f7f57400ef631ff0ef2837c
  | 7, 2 => 0x2df4cbec2de3d37c2dd5e4112db947482da924992d4d54c12c9841612c60eef42c32132d2bb7e6892bb4b08e2b8ad2742b3039a22a8b74442a4637d529d6a59d29c9cb492996a85b2955d3972942605f28ecd6cc2874461f286739e7284533b42830cf202808992627ef4def27872db927010f8626ed012d26c9846c263823422626057125263a5924cde72424c03f5024a6134a23e818dd23e4105723b0b507231160dd2287efb022779e7a22725c4622471aec21d6d258216ad1a4215a0dca211b972d210a49bc20814bc4206c213a2048352a20044b421fde30151fc469311f879ae81f296a971f25bb281f14d9b71ef355aa1e7bd6e81e739e151dfff1a5
  | 7, 3 => 0x3ca0104b3c928dfb3c7c441f3c4e2a8a3bf3ddfa3bcdc7e53b2a57b73a99cd023a046aa139f7320a39cda84039aa4f6c399ae1d239965848396fe2233915699f38b0179038879a0738773ab038769a903865c14c38650d4238591bb537c10e6437bf091a37aba67c37944ef93751f8ab374100aa3722316637057e5b366d6c1535d968a534e311c934b7dd4434a5df6934647388343104be34070e2c33c46882338b1457337098c03360906f333a7aef32f5b1f632c69f3432998b1f3261a4fb3249bc69319fb83d319a2cef3134e2c2310ec67b303247ff301817923005a36f2fe2a9302fb5f1b62fa690372fa0d4092f2bf40f2f23f8c02e5afc922e08640a
  | 7, 4 => 0x4cd1a6274cb48ace4bfbeced4be3f7294bce73ae4b9758b14b59e9114ac22d124a9f577c4a46619c4a42829849ada8f149a58b5a499b5245486b9cc54867ef6e481bd5564819470e47eb6a7f47eaeeec46fb7d6146b29f8f468c61644673feb845f94b6d45ec42b745bd00e645b3e4064547220d4526434944920f61441ec4fd439c61584368e41d42dc809042d94c2d42b50acd428795ab4242dd084197cdb141953c0c4168db1b415b09e64118ee33407e9ace407a1f24406e5fb53ff162513fe0c39e3fdd96333fd2a7f93fcfecc43fbed03b3fb0d59a3fa3e6e43f85f35b3f7840603f3cca1a3f0c18a63ee6e7bd3ec4f5c93de681683daf55993ca6e70a
  | 7, 5 => 0x5f27a4545edbe11e5e7bfcba5e6399fe5e5a71095e4828855de69a595de14e8e5d0113855cafb8405c47f1045c4051925b45e9a95b3cc0b45b3c93485b17aa895aece18f5adffc4a5ad5b20e5ab0cd725aad42de5a802ec95a79a54a5a4eb54a5a14acbd59cb15b459ab124c59a936995980d09958ec8b5b58c7185158c18df1586b04e857f9fa3457cf313a577ac78a565e118d56382b0255ddc9fa556ac1fb55204f80550c774c54ed1da954e3a07254617bf9538441b2532868ae52c5b1a6527f44e1524d11a652029f2b51e1ba97519b593a517d4c055142489f50e906c7508168074ffb3acc4f84e4414eb014614e1ec6ec4df74b454d8a81ae4d24b39b
  | 7, 6 => 0x6d70ac7d6cf563656ce2ddcd6c8275816c30dafa6c1cce2b6c05f1da6bd5cc8f6bcd14fa6ba54f8e6b78b4ba6b3dc66a6aa680f36a94d0306a41b07369cc03c769c67d53699f49ad68dc1bbe68b3573468832f496873589668631d32685d09e46817f3f767e6345167d6a2c867c664c367a573e5679a9a75677cf65c676ecbc2676c970567353b4c67112ea766c8a3a166aec4fc662362ac65cfb0726535e8786504981964dfb4106487385b647b5c8b63c8b048639a5bfb62b0852e628562b1628070ac627d29de622d0e0961f9917361eeb4f561eb0e4b61cd631361698806615ea2ed6158d64e61204c1e60ea54f260808b51606e3db1604c64f65f31b6b8
  | 7, 7 => 0x7a7ac71a7a76ac3e7a3163c879ee01c979e942d579abc871796641d97954fd9778d0df7878680bb17760f91a77540ede7732362376c34fab7685a3e8765f42f57646ebba7603a2dd75b1012475acfccc754de68c7543508b7519eab674b25d3b747f652873f22cab73e5a4f873b1119373a59f567394cc8b7367f393733d94747333b50673293b6572df1e8672aa9b727289d0a07232f81a71beff477162bd45711d01537111845170f1209070cd5ae470a1cd2a70696ce17052406f700464d16fcb1ce26fa224ac6f508a4a6efb140d6efb10186ea0b9a16e9943396e7d846d6e66b58a6e4253e66dd75c4c6dc766ec6da3a4906d9722a26d7b8cdc6d7263e7
  | 7, 8 => 0x8aeb1c628aa94f158a9f31418a7a9db88a13b1b389d5589f89c5cf1189554cc588d6051288b5fc0488765b898856635b881a721687f92ca187f28633878ae525870ce97986f582c486e1fc9586de27e0859d96c6857f14668578b22a8556d96f84f31fa784dd20f18369c1f58346192582d5b01f82b71666827719248264d65e81a8f56781a390aa8147aab0810bc5d8810ac0a1807fd65d80659db77fcd71f67fcb0c4b7fb7b7577f8aa3427f76c45c7f6f8a4d7f67f38e7f4b0fa57f18940b7eed37017ea55dc77e8b45127e6b005c7e62c7897e51f76b7d945c937d19276c7c5ce5bc7c0f957d7be4edde7bdfce387b38ee6a7b0f0c587adde4597a810ceb
  | 7, 9 => 0x9d7453f39d72802a9d66305e9d185a189c6b6d939c5adff79bd8bd039ae530269ad44bbd9a3b7aaf99f4b2f699bcd1b4999d7d6a997cc634990b319d98c68592989f4104989594fa989146639885625f981d3ae39819682497c75886971dca5a96abce7396642817965c958995fc3ef995a8d53d956e409e955cb4e8948155ab93ecc457935f586493157a5292ae190992acd3a99293e89c91ce7232917c4a279176a9b49132cadd910a122a90d116f790cf140290c9ffdc90c2bf6890411bec903e54b58f68e0b38f4ddcde8eed864e8e1210f28decc4d98dc95dbe8dac0aac8d81a98f8d6fb2f18cf46d2f8cbaa03b8ca085fe8c876ad58c770b7e8b7b670d
  | 7, 10 => 0xadf95653ada61f2ead40cc1baca3d123ac75ed0fac56a9b2ac08d977ac08012baba47bb8ab86e44dab2d826fab2a8c67aadfb3faaa5dbcceaa452991a9f47719a9a3ddcaa99d21e0a99cd265a938f95da927f774a8cec18da833322ba80cdc12a7e9d052a7a89095a6ff37b5a6bdcddda66962e6a6616d3ca651a406a6496b33a640a41ca5e581dda58f85a2a4dc312ea4c467f2a4c294cea4814538a48138d5a3cc32b4a33be304a30914bca305c557a28e19baa279624ba25d4fe8a21167a3a1c90aaaa1a05936a186a4eda1827db4a153e655a141c776a0f982e0a0b1fca3a01980d19f2bf38e9f22b8149ef3b74e9eda370b9ea8ad009e45e69f9d93a076
  | 7, 11 => 0xba4894cfba30ed10b97a58bbb96ffa0db966479fb9432115b8e5792ab8d9e297b869ccddb7be5aaeb7bc51e7b7a27342b79526a4b76a8c4fb725776ab68ad78fb6705d8eb62bf158b5e1844eb591592ab5902909b566e59fb55d9105b4e51f2fb4d57877b4c201a3b4a6978cb4a4ea48b47971a3b46e0e7fb4265a72b41d317db40a135bb375ce1db36c0fb2b3685359b34bd9ffb31eb77ab28503beb2614162b23c3b1ab20837f8b1fdac51b1f7fbadb1de7de7b1a3411bb176d427b16c7579b1514e89b13f9c81b0ec7e09b0da6afdb0afa203b04a1743b03d0705b02cc8b1afdef203af628e12af1e262caeb5e1d0aea873a6aea494a2ae3592bcadfd644f
  | 7, 12 => 0xc977419bc966aa23c8f6618fc8c9026fc8b0bc41c89243e8c8799d01c86c96d2c85246a6c803b5f7c7db80e1c7b58e37c7807e31c767c461c722c4afc71fc81ac6df3be8c69dee70c5a89f78c58fd823c4f3c18dc4cc83fec46a85ffc452113dc4454f72c3f4e6e3c3d7f3c3c3c18b93c39e49b8c360a1a5c29e14efc2436098c232b877c1a3755ec1969878c1707d4bc1438dfbc1009540c0922250c08ebf54c085e4aec06c0609c01521cec0062f0ebfd7c0cbbfd53b9fbf8f35c5bf66a834bf487896befb92b4becb0a92beb104f9be433933bde508e2bda51ae4bd5bcd54bd1ab141bcf03cf9bc60d16abbb9d3d2bb887e76bb35131dbb2bea28ba9c640e
  | 7, 13 => 0xda22dec4da15412dd9d86c49d9466881d8cd705ed8987093d7d9efbed76bb5dbd751d736d751856ed6b6e734d64732f5d5ffc9a2d5f72ec6d5dff9fdd573dae1d5477b7ed5207e7ed4f57348d4d627a1d4c8b3d0d466f399d3fcff7dd3ef7d21d3eea4d5d3e6bbecd3b44c3bd3571d07d32cbde8d2d775c0d2c53f02d2aa61abd269a77ed25644e0d1a7ae52d195e9f8d09eaf9cd01f45fdcfa7a9c5ced1b316ce8f36dcce6f06e6ce52f9a1ce320ce2ce317d5ace2e5755ce2747c6cdb26b80cd6d5593cd4803e3cd3ae17acd197cd1cd0c435fcc86101fcc67dc7fcc1e053dcc09ac2ecb5c187fcb53dfaccb3126fbca8574b6ca73a4a4ca622863c9eb1f2a
  | 7, 14 => 0xe87c7351e869473ce866f3e1e7feb3ebe7c7a543e6d8a316e6cd35a2e6c3761be6b1ae3ce6aaed47e6661804e6048775e5d537f9e5cdd772e5baff53e5bab4fce59b1104e56f5d9ae5423ef7e538a81ae4d6e0a3e4aea01ae3e054e6e3b180c3e38796e2e35cc72ae34dadace31bb6c7e3128dd2e2ed571ce2c4d993e2c3e572e286db08e2719236e24f07c3e1e80fc0e164f719e08f715ae016a831dfa88eb9dfa7293edfa4fe58df656353df03824fde7a6e86de77e4a2ddf86865ddf7daf6ddf7d386ddc853e3dd82a33bdd580b4fdd46e54add32f182dcf8f7dcdc20ac21dc190e34dbc56ea0dbb620e8db61cf48db5f4acddafe35ccdaaaa38eda48fb0b
  | 7, 15 => 0xf707e81ff68dea88f675da86f66ff5e8f6267893f61f6178f6182104f60193f7f5e2db17f5805072f51e6bd5f4ce2d72f4a423e9f4995db3f455b0b0f3f1355ef3a77070f37d4792f367728ef356e985f331bc3ff30640ecf300452cf27dee33f23575bcf1fe0360f1d1c3c1f1d10e6ff1aa71f6f165d328f108aff1f0be3d76f038ea50eff14a6eef9c31e1ef8b2bfcef1a9296eedcafc2eeb213ebeeaaae61ee894606ee874af1ee35efacedff4ae2eddbee4ded63a11fece046c1ecdc901decda6537ecc5cb2aeca9c9afec6e8ee7ec5129a9ec4ae460ec3903c7ec268398ec089689ebbeff6deb9e1ad9ead47602eace13c6e9e12670e8cb42f1e8bab8e2
  | 7, 16 => 0xfee2e0c2fed4e621fed227d0fe609339fdfd3b6cfdccc08dfd977f69fd1ef78bfcef67f9fcec1e9dfc99186dfc28594efbc7ad2efb810b30fb3dc0b1fb2abd33faea6e76fa9ef1a2fa0187f4f9f85efff9f77a77f8f9f19af8f8ac3af8de76a6f8614b10f84f7ee7f821a1bdf7a84e94f7a0f73ef70ee5b3
  | 8, 0 => 0x5111b3845072fcc44eb1e7524c034b734ae5bac34acbdc1e48a30f484842b8b843cfd02243cc419642de0743411da5b740b9cff8400015073ecde4943d41059b3cc117773c0c48d03bcc4b8e3a9cdd1a3922a460386dc67534bd92e333e83ed83263f9b831bd3e1b315f0dca30b17a1b30a941482fdad6522ce9fef52cbd25fd2bdf030a29a772d928a5bcb427f3768b26f8d6fa26dddbc726c5dee725db464a257200952547379b2358f6eb20c3fe2c201dd60b1dbf2e791d1de2b21b22957d19c3701b168319a4147387c814352eb410bcd6ce108a262d0f970d4b0db6ae6309efeca509d69a710766c93f07540f08056ee26d044918ea02c7e1c601c0cf2f
  | 8, 1 => 0x91eda2fd917f8e9790c0e8458d44af8b8d29a2818cac4f718c1ee6088afce0bc8969c355878389bf86bb277685db4289859d96c6857337a7855ede9880d5b09b8077f7197dd7bdf57a98c06579fc07f679db17187985c09778e4682f773a3b4c76b0ffbe768bc9317584e273752fd48173e927a1739f2b39711184516f36b6b86ee55b736e04382c6d97aec66d7b8cdc6d7263e76d6ed5cb6bd02c766bb673cc6a2f9d676a04d46d655e0be16482b4d96438425e63b2ef3860f5b64260546a1f603fd0125e4f53365e4e7aea5e471a635be34c245a24f22f58871ddb56c7b29455da718053ebb6ee5390ad1951f4736e51e678cd51bfab7251726d4d511c8af0
  | 8, 2 => 0xdb9c4d56db2c04c2daaf4034d9e2caf7d99d6794d87e9d01d71460e3d62a8a16d5f72ec6d304bc80d2c7c583d2a1a93cd24ac501d15b5376cdef7705cdc8ba32ccfad581cc669043cb78c448c9d81675c63fb68ec638f60bc3753fb4c1ad5ec7c016ba9bbdc06684bdbc8780bd4946fdbd15572dbb6e9c90ba427f45ba06664cb535655eb492f31bb3f4240cb34cace1b24f2404b1295a81ae739e3fad7136f2ad1f9a1cabd3209daabb0592aa70fe3da9e770fda9536d8da831e22ca7de7870a6ea9da8a5c3c151a51431d7a3ac4ce7a304b735a1d1a5bba12329819f2309dc9ef0436e9e05792c9d3b975e9b0132a197a2ad88979476b896f519d9950b5352
  | 8, 3 => 0xff123350fdf4a2a0fab21684f8f9194ef8037aa5f6b00b97f522fa4ff2c5148df20549faf1dccc71f1cc6d1aef2e9b0fedfb11d3ed070007ece046c1ec4ae460ebe13684eace13c6eaac3b0bea3d5493e9877a69e72b167be71fa43ee6fe5703e50d18f3e4e004dee3e0a6aee03fa7b4de2570bcdbdd221a
  | 9, 0 => 0xf9554771f61649e1ee12c54deab44034df3078b4c0a94172bc1d1430b749d50ab40748eeb158ad0fb03b1c5fa423463062a89ff75d017f515a785beb575aab963ef2c93017a485a0167ebc1d043aed2d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff3333ffffffff0000ffff0000ff00ff00cc00cc003333333322222222ffff0000eeee0000f0f0f0f0e0e0e0e0cccccccccccccccc00ff00ff33ff33ff
  | 0, 1 => 0xff00ff00dd11dd11ffff0000cccc0000ffff0000ffff1111f0f0f0f0f0f0f0f0ccccccccddddddddff00fc00cc00cc00fffff0f0eeeee0e0ff00ff00ff00ff00
  | 0, 2 => 0xff00ff00ee00ee00f0f0f0f0f0f0e0e000ff00ff00ff00ff0000ffff0000ffff00ff00ff22ee22ee0000ffff1111ffff333333333333333300000f0f11111f1f
  | 0, 3 => 0xaaaaaaaaaaaaaaaa0000000033333333ffffffffaaaaaaaafffff0f0fffff0f0ffffffff00000000fffffcfcccccccccffccffc0ffccffc0aaaaa0a0aaaaa0a0
  | 0, 4 => 0xfffffafaeeeeeaeafffff0f0fafaf0f0ffffffffccccccccfffffff0fffffff0ffccfcccffccfcccffcc0000ffcc0000ccccccc0ccccccc0ff0000ffff0000ff
  | 0, 5 => 0xffff0000cccc3333ccccc3c3ccccc3c3cccccccccccc0000ffffffffeeeeeeeefffff0f000000000eeeee0e0eeeee0e0ffffffffeeeeaaaafffffefeeeeeeeee
  | 0, 6 => 0xfffff0f0ccccc0c00000000011111111fffff0f0aaaaa0a0cc33cc33cc33cc3300000f0f00000f0fff00ff33ff00ff33cccc3333cccc3333ee11ee11ee11ee11
  | 0, 7 => 0xcccccc00cccccc000000ffff0000eeeeff00ff000000ff000000000055555555ff00ff00cc33cc33ffffffffaaaaafafff00ff0000000f000000ffff3333cccc
  | 0, 8 => 0xff00cc00cc00cc00ff00ff00ee22ee22fffffcfceeeeececccccc0c0ccccc0c0fffff0f0fcfcf0f0f0f0f0f0f1f1f1f1ff000000ff000000eeeeeeeeeeeeeeee
  | 0, 9 => 0xff00ff00cc00ff00ffffffff11111111eeee1111eeee1111ffcccc00ffcccc0011111f1f11111f1fffffffff44444444fffff0f0fefef0f0fffffcfc00000000
  | 0, 10 => 0xff00f00fff00f00fffff0000ffee0000ffffffffffffaaaaffff0000aaaa0000ffffffffeeeeeaeaffffffffccccc0c000000000ffffffffff00cc00ff00cc00
  | 0, 11 => 0xffffffffffffeeeeffccff33ffccff33fffffefe00000000cccccccc99999999ff00ff00ff11ff11ffffffffaaaaeeeeff00ff000000cc00ffff0000aaaa5555
  | 0, 12 => 0xffffffffcc00cc00ff00ff00ff55ff00aaaaeeeeaaaaeeeef1f1f0f0f1f1f0f000000000fffff0f01111111111111111ffffffffeeeeeeaaffffffff00000f0f
  | 0, 13 => 0x3030f0f03030f0f00000000fffffff0fffffffffffffafafffcf0f0fffcf0f0ffffffffffffccccfffffffcccccccccff00ff00ff00cc00ff00ff00ff33ff33
  | 0, 14 => 0xfffffcfcfffffcfcfcfcf0f0fcfcf0f0ffccccccffcccccc0f000f0f0f000f0faaaaffffaaaaeeeeaaeeaaeeaaeeaaeef0fff0f0f0fff0f0ff00fc00ff00fc00
  | 0, 15 => 0xff00cc00ff00ccffccffccffccffccffffffffffff0000aaaaafafaaaaafafaaffaaffaaeeaaee00ff00ff00cc00ccff00ff00ff00ee00ffffffff0000ffff
  | 1, 0 => 0xffaaffaaeeaaeeaaeeeeeaeaeeeeeaea0000333300003333ff00ffffff00ffff0000ff000000ff00ffffffffccccffffffffffff0000cccccc00cc00cc00cc00
  | 1, 1 => 0xee00ee00ee00ee00ffffff00ffffff00ff00ee00ff00ee00ccccffffccccffff0000cccc0000ccccfff0f0f0fff0f0f03333333300000000fffffefefffffefe
  | 1, 2 => 0xfffef0f0fffef0f00000030333333333ffffccccffffcccccccc0000cccc0000fcf0fcf0fcf0fcf000ff00ff00ee00eeaaaaaeaeaaaaaeaeffeeffeeffeeffee
  | 1, 3 => 0xffffffffccccccc0fcfcfcf0fcfcfcf0fffffff0aaaaaaa0cccccccc88888888ffffffff00000f00ffffffffffccffccffffaaaaeeeeaaaa00ff00ff00ff00cc
  | 1, 4 => 0xeeeeffffeeeeffff0000eeee0000eeeeeeeeeeeeeeeeaaaa0000fcf00000fcf0eeeeeeeaeeeeeeea000f0f0f000f0f0f0033003300330033ffff0c0cffff0c0c
  | 1, 5 => 0x1111555511115555ffffffff00000303ffffffffcccc0000ffffffff00cc00ccffffffff00ee00ee1111101011111010ffff0000ffff55550000000055550000
  | 1, 6 => 0xff33ff00ff33ffeeeeefefeeeeefef0000030300000303ffff0000ffff33330000000000005555ffee0000ffee00001111151511111515ffccff00ffccff00
  | 1, 7 => 0xffff0f00ffff0f003333330033333300003300ff003300ffffffffaaeeeeeeaa000000ff000000fff3f3f0f0f3f3f0f0f0f0f0f0f5f5f0f0ccff00ffccff00ff
  | 1, 8 => 0xeeeeaaaaeeeeaaaa00ff00fc00ff00fccccccccccccc8888ccccccccffffcccc0c0c0f0f0c0c0f0fffffffffcccccc000000000033330000f0f0f0f0f3f3f0f0
  | 1, 9 => 0xff00ff00ff00ff33ff00ff00fffffff0eeeeeeaaeeeeeeaa0000ffff0000ccccff00ff03ff00ff03eeeaeaeaeeeaeaeaff00ff00ff33ff00fffffcf0fffffcf0
  | 1, 10 => 0x30f0000030fcccccfcfcccccfcf00000c0c00000c0c0000000011115555ffffffff00000c0ccccc0000dddd55555555111155551111aaaaafaaaaaaafaa
  | 1, 11 => 0xeeee0000eeee0000fffffff0ccccccc0cc00cf0fcc00cf0f00ff03ff00ff03fffff0fcf0fff0fcf0ffffeeeeffffeeeeffffffffaaeeaaeeeeeeeeeeaaaaeeee
  | 1, 12 => 0xffffeeeeeeeeeeeeffffffff00003333ffffffccffffffcc3333303000000000ffffffff55550000ffffffff00330033ffffffff000000ffcccccccccc88cc88
  | 1, 13 => 0x3333ffffeeeeeee0eeeeeee000ff00ff000000ff00000000ffff3333ff00f000ff00f0000000fff00000fff0ccffccccccffcccc00cc00cc00cc00cc
  | 1, 14 => 0x1010f0f01010f0fffffffffcccccfcffffffff000000000003333330033333300000000555550500000000000003333aaaaababaaaaababffeeffeeeeeeeeee
  | 1, 15 => 0xfffffcfcffffffffccc0c0c000000000ff33ff33ffffff00cccccc00aaaaaaafaaaaaaafffffffffffeeffeecccccccfcccccccfeeaaeeaaeeaaeeaa
  | 2, 0 => 0xccccccffccccccffffccf0c0ffccf0c0ff00ff00ff00fc00fffcfcfcfffcfcfcccc0c0c0ccc0c0c0ffffffffeeeee0e00033003f0033003fffff0000ffcc0000
  | 2, 1 => 0xffccffccccccccccfffffcfcaaaaa8a8ffffffffcc00cccc5511551155115511fefef0f0fefef0f0000011110000111100000f0f03030f0fccccccccddddcccc
  | 2, 2 => 0xff000f0fff000f0f0000000033003300ffffffff0000eeeeffff00ccffff00cc00ff000000ff0000000000000033003300ff00ee00ff00ee00000f0f05050f0f
  | 2, 3 => 0xddccddccddccddccffffff00ffffcc00ffffcccccccccccc0000ffff0000aaaaccccccccccccccc0ccccccccffccffcc00030f0f00030f0ffffffffffffff0f0
  | 2, 4 => 0xaaaaaaaaaaaaafafeeeeeeeeeeeeeaea3333333f3333333feeaaeeeeeeaaeeeeffffffffcccc8888eeeeeeeeeeeee0e0ff00ff11ff00ff11ccccccccfffffcfc
  | 2, 5 => 0x55551111555500ff00ff11ff11ffccffc0ffccffc0fffffffffffffffcfcff00ff0fff00ff0f00000f0000000f000000000033333f3f0011001100110011
  | 2, 6 => 0x33333030ffffffff0000000f000000004444444400000f0f33333f3ffffff0f0fffcf0f0ff00fe00ff00fe00ccccccccccccc0c03333333033333330
  | 2, 7 => 0x30f030f030f030fffff000fffff000ff3f3f0f00000000000000f0f55555f5fcccccccc0000cccc0000ffcc0000ffcccccc0f0fcccc0f0fddddccccddddcccc
  | 2, 8 => 0x33003300330033003333333333330000ffffffffffccccccffffffffff00ff003333303033333030ffffcccceeeecccc0000000f0000000fffff0033ffff0033
  | 2, 9 => 0x3333000033330000ffffffffffffff00ffffccccffff8888000000000000fffffffffffffffffff000000000000000ffffffcc00ffffcc00ffffffffffffffaa
  | 2, 10 => 0xffffee00ffffee00ff00ffccff00ffccffffffffffffffccffffffff33330000ffffffffffccff00ffffffffffaaffaafffcfff0fffcfff0ccccffccccccffcc
  | 2, 11 => 0xff33ff00ff33ff0000ff00f000ff00f000ee00ee00ee00eefffffffffcfcf0f0ffffffeeffffffeeffeeeeeeffeeeeee0000003300000033ffccffccaa88aa88
  | 2, 12 => 0x33ff000033ff00000000005500551100110011001100ff00ff00ff55ff55ffffccccaaaa8888fffffffcfffffffc0000000000000f0fffffff00ffccff00
  | 2, 13 => 0xffffffffeeee0000ffeeffaaffeeffaaffccffccff88ff88cc00ff00cc00ff00cc00cccccc00cccc1111000011110000ffffff00ffaaff00ffff3300ffff3300
  | 2, 14 => 0xffffff00aaaaaa00ffeeff00ffeeff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x48180a1140481402144030080213402808021240483810114030140210407020021040303c040140683c18014048381001403014040b406814180b40481814014048200207403014040440180802004
  | 4, 0, 1 => 0xd018321840481802004048380a014048382e014018142c01404838021540181404114
  | 5, 0, 0 => 0x128180a0c05a8b00c05060b54341c030643ea2c0e014021451581854010aa8a40c050600544a060b83016a280e03810015138700c0500a8744c060280544a240308c3ea1b0e088421f50d87040010fa8240c080087943a1c070042aa1b0481810015
  | 5, 0, 1 => 0x3014180b1b2894120e0400544a09030042aa1b1a818102150d8700c340fa8b01c08008cd436060400420a1d0301402335128700c0802286c640c1887d4581c0301422a1b03030600151782018010fa8b00c050602d412060401402a1b030205c1f5
  | 5, 0, 2 => 0x303c18011b28f418010a0f140c05060446ca2c0e00c0a0150283002141b2818760c0087d40009070200283a030e402335160181e0c00a8b0380e0085543a1c0701402a250303c1801512818100c02282018010f8e1458090702002a371a81810015
  | 5, 0, 3 => 0x160240c0500a89412060280540c46060043ca1b2281810445128700c0805a86c12060404544a090305c02a1d218180a0150e81418110a28b00c05008cd458060290802a1d0e018720150d87082401fa8701c08008f1436090400428a2c02830023e5
  | 5, 0, 4 => 0x12870823f0fa86c400c0f845494060403016a2c0e0180200512834100c05a8b092030280544a060403016a00048180a0140181418011b28b0380e0280549006040a802a1c1a83810015160701c1700a8b00c3d0600540c05210046ca2c0311c18015
  | 5, 0, 5 => 0x160189e0c00a8b00c0c0084d434090302002a4e03020180b50d820184d00a8940c0c0084d4360c1a07c28a1d030f4181151601818010028b00a0c00849458430301402a2503130181f51282018040a28b00a0c08851456060400496a1c03014023c5
  | 5, 0, 6 => 0x48181c0800a818100c020794a61c0702002a1b060c43e1550d8181e0c00a86c400c200054a4350302002a2c0e0200207504030621f28a86c120e0400543609030042aa1c04838100150303002001b286ca00c1887d46e06040a802a1c1a8180a015
  | 5, 0, 7 => 0xd960100c00a86c0c570087d44a060400420a2510030021f50d8240c0500a8701206028054380e040046ca1b048182e015161580a0c00a8181e050600544a080602c28a1a03020540152a9500a0c00a8b07a0c0085144a030403008a2c0181418115
  | 5, 0, 8 => 0x3020180b0f281418010a0f143a1c0702022a2c03030220050d834100c05a8940c082102d4584f0600428a52048181001512818b60c05a8740c39008cd43a3d0604428a2c06004001452d16418010a28940c0c02055436350306402a3a0e01872015
  | 5, 0, 9 => 0x128180a0c0228940c46060054580d0283002a250482002145128182e0c0228700c05008d94365e060c43ea1d2c8300214515818102a08a9740c081500545806028307ea1b03020185c50301418111e28180a0c05805456081500428a2501820180b5
  | 5, 0, 10 => 0x300d40c0800a8a038060500543a1b0403062a061e830023c50d87010310fa8741c08008cd458490301402a2c0e038101150681418011b287438060284544a060602c2aa1d0e014021452f80c0a0c00a8b00c050601144a090302022a2c0183002005
  | 6, 0, 0 => 0xd80c100c008d98ce1c040043e146240700c08200058581b0e038100160d818cc0c008f18100c00994285160d81810642000580c080087c666360d81818110a8f18c006040043e3360d8701001310518581b03140180160d818180b008558c21b0302018016030c818010f9458360c200442a146
  | 6, 0, 1 => 0x2181810010f8798382b031c0021f60e86c0c08009bd8100c0f844281e60d89038220087d83806040043e6e63686c6a060400583606360203e1160e018102a009458d60e040303e116350700c080087d83837030203e1160006c12060400544a1c031a4021f60e86c4c060404580c680607c221e6
  | 6, 0, 2 => 0xd8700c2a008558f00806004283c616018100c0081d8360c009942a1460e86cee060411183a1b031d802156129d4100c0f851836063a8307e1f61282018010a0f1836060087ce81560d8201801398518361c03020027260d81810710f8458581b2480c100162401810010f8cd8001d0301418115
  | 6, 0, 3 => 0x160700c0e0400584a0604030223c60607c22150a1458360c0087cfe1461290c0c082000584a0604030160160d8700c7e1f87d8fa2c07020180161281810013e0cd8a41d0e018100160d81818013d9e98001b04030621f51600c10050600584a1c070043e1561287044080087d85825031e418016
  | 6, 0, 4 => 0xda200c08150058c01c030043e1560ea04100c0085184e1c1b8181001612a1c100c0085183a1b031f8183f60e0ac0c081087d8582503020183f60d87010860085183608060c43e85612a1018010fa0d8588204030021460d8c8181f088519021c040043e1460e86c0c08088cd8361c3f2003e146
  | 6, 0, 5 => 0xe8180a0c008798901c030043e15612a38820c0f845858250b83002146128190e08060458361c031c0800160323418400094583608061007e14612818640c0087d83a1b01820181160e0180a010f879836060607c227f60d831181f0aa2d8368a0407c22146030203e11448cd838060087c2a636
  | 6, 0, 6 => 0x290700c080087d83a1b28030021460e01810010fa5983695062503e7f60da1126010f85183a1b0e0042a1460e86c0c0c00a4983606040052233616094060c008558581b2181810016128700c08150058361c032411e0161606c100c0885185806060042a1e60d870a0010f8518360604030800b6
  | 6, 0, 7 => 0x4d81810010f8cd9341c03014021f6128700c0520005836241a818100164c818100c008798588e0301418016128180a0c009898582502830021460d81818010fa6183606380043e336128700c08008d98581b04030021260e0ac0c08009898360606044081560d07010010f851836064b82080016
  | 6, 0, 8 => 0x128180a010f8cd8360634030800160d818183f0fa858361c50020021f60e86c3806088558582506820180164082018010f85193e1c03020021f60d8900c230087d80c084f0043e5160d81818010a8d98369d0e018100160d8700c500f845858250305c181160006c400c0087d4581b0305c189c6
  | 6, 0, 9 => 0x5581818400085583695042503e3360d8700c0800aa9836a90403002a860d82018a700a998360606294021560d8700c08200858361c03020026560d820021f0a2918360c4007d4214612874100c4e0518341c030203e1160e86c0c50060458361c0302146016161e00c0806005836060410002a26
  | 6, 0, 10 => 0xd830021f3d05183606361f9001f60d8700c0800ac583806380043e516560700c010f8558360658030023c6030201801579458361c4a941281f60e0183e114485595c1c03020021f61290c0c010f8558581b0e0182e0165681810010f8cd84a0c0f8442a146160940c050604595806060043e7a6
  | 6, 0, 11 => 0xd8716408200058d60e04030800162706c0c0c00855838370302080016000b00a0c008514581b0e0180a016031a0184000879836064f0043e156128743808008518a6520e018100160e86d2a50062518be250182018016160940c080601183606040843e336300700c08009f180c05060043e1e6
  | 6, 0, 12 => 0xd818181f089e983606041c4800160d81818015785583606041103eb56031d4100c0f87980c0806004781e612871320e0400584a0646830800160403080010a07984a1c5a020021f60e0ac0c08430058363503020024460d81872010f8cd836540403002b360d8f4181f08851836063602080016
  | 6, 0, 13 => 0xd8701c080f84583806040843e5160d8700cb80087d800250302018045000b00c050604544a0d0403002366060043e890a8518360c0087d6e146160940c690600584a1d0e0181011603038100c008d98361c030200204612818100c009ed8361c030216c0161b81810010f8cd84a1d03020180b6
  | 6, 0, 14 => 0x12818ea0806101836060403080be603030021f5e9458184000854285163e8b00c050600583a1b0e0183201612af00c08060058ce06040043e336128700c680087d83622060043ebb60e0ac0c500087d8741b03020023360e86c0c085d04583606042e4023c60d8181001310cd858252481810016
  | 6, 0, 15 => 0xd80c100c00989836060407c22c366102018010f851858060403002c161606c0c8d0600584a0604300021f6128740c680600591c41060043e1e60d818181f08add8361c5f820021f6568700c010f85580c8704030021e6128701c050087d8001b03030681f50d8712a940f855858250322810016
  | 6, 1, 0 => 0x3e838100c0f845858060b830021e60e01810013114584a9903030021560da5418940fadd80c0c200442a516128700c700087d8360606100027f60da281040008518581b0302018c5612818100c6207d84a08060fc3e1460d8700c210f85595a1d03030021560d87006082000583a1b4a83128156
  | 6, 1, 1 => 0xdb2010010f85183659060043e1460d818fc800f8cd83606360043e1563583818010f85584a1c030043e0060d8201840008f9836060431c023360e0dc0c010f8558b41b03020180160e86c4c06008558581b018201811612a38820c2000584a8e031d4181f6160940617060058361c030043ec66
  | 6, 1, 2 => 0xd8700c083e04584a434c818100160d8181042200058581b03030029260e9e00c08060458582501814180160d8700c190087d8360645021940160d8181086008cd818010f854281e60d81914082004583a060702018116160180a0c008798521b03030021560332418010f879836062d83080016
  | 6, 1, 3 => 0x5681818010f85583a0604031381e6128700c081087d83806670043e63612a5444080607d8360806334021464102018010fb31836c8031c0021f61281810010fa898361c03140800160d8181076008f184a0634030021f60d818a00c009898361c0332c021f60d8182e0c008d98361c03004c4156
  | 6, 1, 4 => 0xe0ac101f088518341c03028021f61281818010a8f18360604005a03363b9200c082207d9342c03014180161283080010a85183606280043e33603030021f3f9458360667830021f627018100c008d983643030203e1160d8180a0c008d98341c0302080016030303e110a8798d64307020021f6
  | 6, 1, 5 => 0xd818100c00b498360806005a2146000b00605060054368e110303e1160e8180a0c008f184a0636020021f60d87082010faed84a4303014021f60d01810010f8cd84a270e0181001612814181f0885183a1c03020021e6128744c06040058380604218025160e86c0c010a8cd8c0060407c22336
  | 6, 1, 6 => 0xd8700a010f851836060403002d460d8700cc70085583a1b0183002156160940c08060b580c08061007e516128700c0800989858250e020021460db200c081087d8361c031c0881f60d8f418400085184a06041c4021f6698700c080087d8360903020800160e86c2e0c00851852250302018016
  | 6, 1, 7 => 0xd87010010a0f18368e10030021f60e86c0c17060458582503020180b60d870120604005836da01820180165a02018010fb059b2ac03030021561606c18010a8518360806360021460d81810010fb5d83806280043e5160d8181840009e98361c03218021560d81810d60fb558581b2b02018016
  | 6, 1, 8 => 0xdb6c10010f851836760087c2a1461406838060400583606061007e156128740c08008cd83a1b06820180163001872010f8cd8361c030143e11612818100c0faf9858250e018101160e0ac0c08009f184a69060043e1460d8701c08200058581b0e018109c60d820021f3785184a060403002736
  | 6, 1, 9 => 0xd0700c010f8558361c03020223c603020183f0f8799bc1c03020021f612a2810010f8518361c03020160160d81810016e87d8361c04100221460d9240608200058360806004e41460d87032220087d8360e040043e3360d8700c010fb718581b03030221560d9dc10440f85183806040043e1e6
  | 6, 1, 10 => 0xeb840c0806005858063f01418016128740c08063818369903020181160d0701c080087d8746003020023360da38829e0087d8a61b0e018100160d9dc0c702207d85825031a01801635a641c08060059b4080637c02516000940c080602d4a41c040043e1461281818010f9fd84a06348303e116
  | 6, 1, 11 => 0x12818100c058d984a06450203e11612a640c0506005838060407c22e460d8700c080092d90206060043e15616038100c008518361c031a4021f671818100c008f18fa0e04030800160d9f8183f0f85183ae203020180160d94018940fa1583a0602830021460d819b6080f84583a950702018016
  | 6, 1, 12 => 0x128700c500087d84a1d03030027a60e86c0c32060058383703014021f60da540c080601183ae603020180160da3838410f845836da0637c021560da55b6084a07d8361c04004ca1460db94820c1f87d84a1c040043e076161e0100c0085184a1c030043e7a6128740c0c4e0558361c030c8021f6
  | 6, 1, 13 => 0xda40188f008518361c040043eea60d8701c010f8558581b031e41801612874380e040058582503030020060d81818e90fba1838080f84428516128700c87028058100c4a07d0a5161287438060085585806070201811602830021f0a07984ae703020180160d8706a08008518d60e02830021f6
  | 6, 1, 14 => 0x1606c0c08060fd836080610002126000747a0c008514c00604100023360e0ac10400085180c050607c221e61282018010a0d98be2c03014180160d891d6010f85195a0602830021f60d8706a06040458361c031f8421f60d90c0c08200058360604030160160d818100c1887d80c0c200042a1e6
  | 6, 1, 15 => 0xda54100c4a0f193e1c03020421f62e8700c08200058368e11030800160d940181f0885184a3d060043e146128180a0c008f18361c03021dc0160d8703e110a851836c803140021f60d831281f0aa1593405060043e1460e98038060400584a0506100021460d81818010fbb58100c0087c28ec6
  | 6, 2, 0 => 0xb00c0c0080144a0604030223660d8700c0800bc583606040313836612819e0050600583624033ac3e1160d818640c0087d858250e00c100160e86c18110a85183606040043e7463b8ac0c082207d95a0604030023c60d8700c08518858581c03020021e60e86c06170600580c0c0087c2aef6
  | 6, 2, 1 => 0x56030021f0a8518360646830026266101818010f8558581b01830021560d8700c17200058181f08a242a1464d0180a0c0f845836060b830026261606c2e0c008518fa0e060043e1560d8700c0800bcd8361c030202204600074380e0400541c08060043ef260e01810013e1458382b0302080116
  | 6, 2, 2 => 0xd8700c502207d9ec1c03020021f60d8180a0c009898582504030023e61606c0a0c0085183a0607030021560d81974010f8558361c030200236612818183f0f855856060407c22336031a418010f8798362603020023c67a8700c080f8458361c03234800160d87082011f87d84a06040303ef46
  | 6, 2, 3 => 0x160940c08210058341c03020881f60e01810010f98d8c01c03020021f60302018cd0094584a1c0407c221460d818400c0087d8361c043e0021460d8900ceb1087d8581b0305c181160d8700c013e0558000602830023c50d818104000bdd83a780303002156160940c5b060058361c0301480016
  | 6, 2, 4 => 0xd83170010f8519ea1c03020421f612818d20c200058581b03014181160d821741f0885184a1d21818100167d0940c170600584a1d04030221460d818980c0087d8360806004081460d8700c087c87d83606028043e3362d06c100c0085180c8a040043e1e6160940c08008cd8581b0682018016
  | 6, 2, 5 => 0xe86c0c084f0058be1b01820180161606c0c08060118361c033ac421f630018021f0a8cd8361c0302002fb60e0ac021f0a8518581c030200a0161287010010fb3183a7804030221462706c380604005836710087c2a1460d88018010faed8361c0c8043e146000ac0c081500543643030043e156
  | 6, 2, 6 => 0xd8700c010fc0584a0645020800161287200080087d95a0c0087c2a146160180a0c008518589507020180160d818829e0087d83806040043eff60d9dc0c08150059fc0645020021f603030021f0abf584a68060043e1460d81818cd008558360604004663c60ea540c050600583afc0302018016
  | 6, 2, 7 => 0x16094120604005836060403002366128740c05062718382b0307c221560da3838412000583a1b0e018e00168106c3806040058361c03004e41560d818e21f0885584a062d83002366128700c08009f18368e20830026262a86ca80806045836da46831be0160d87168080087d9f42c0301418016
  | 6, 2, 8 => 0x14ab40c0c008558582503030027a60d818100c840f18100c00988285160da38820c200fd8360604030810760d8700d064007d8360d0403002366128700d050087d8a406040043e336128181042008d98581b031a41801612818d00c0f8458360682022061f60d80c100c008f1836060410022336
  | 6, 2, 9 => 0x12830021f000518582503140180160daf00c08060058361c031a0021f6560700c080087d8360304030801160d8900c700087d858250e0180215612874380602805836080637c030a60e2d010010f87980c080087cde5161606c9206040058368e208043e3361281810010fc25838082000428516
  | 6, 2, 10 => 0xd83002620a85184a1c4c818100160e01810400894584a8e11030021f60da540c080602d80c0506100021e60009412060400544a0304030023660d8701c050087d8ee06041103e5160da8010010f8cd8361c03064421f616094380e0400580c760087c2a5160d818180186055836088590002146
  | 6, 2, 11 => 0xd818a00c008f184a0806004e614616094920304005a1a08060043e1460d8700c411087d8365006100021460d818021f378558361c030042a3c60d8700c0800a458363503020023361293c18010f8518361c030043ebd60d87080010a8518360606100029263582018010f81d83a1b0e01810216
  | 6, 2, 12 => 0x1606c06170600583a0634030021e60e020021f0a0799361c03020021f6031f8183f0f94583677031103e1560d8900ceb200058d61c07020021f6030203e11199458370e0e018100160da640c0c0085583a1b0303002bd612818181f0880183806340043e1e63001810013e0cd8f008060043ecc6
  | 6, 2, 13 => 0x3e8380a0c0087d8a41c030043e156000b0380e040055ea1c03020800160e82018010a07984a0606004f67a60e86c0c0800c418382b03064021f60d8700c4008855858068781418016358741c08060059340602830800160007438060280543a1c1b818100160302180010f87980c08060b43e1e6
  | 6, 2, 14 => 0xd818d00c0087d9ea06040043e336128180a0c1f87d838060407c221e6128740c08063158341c031f8101f60d8183e110a8cd8a41c07020021f61606c06050600583606042d8023360301418010fc4985606041000233612818100c4e0f195a060403002d460302018c40f879836060610003116
  | 6, 2, 15 => 0xd8700c390087d836bf040043e3360dc5018010fc4d836410607c22bb628030021f0a145836560403080016128700c750407d84a1c03020023c60e0043e150a1459020c0087c2a1461287010400085180c080283002366160181c0c008558360c638042a1461282018013105183a060701418016
  | 6, 3, 0 => 0x16094100c0084980c500607c225161610c0c0e040058d60e04030021f60e0183e110a9458361c030043e7f60d90c0c050087d90259060043e1460e0dc0c080087d836270e018100160d814181f08851858252181810016031a018010f8798582504030221461606c100c4e0518361c1a81802156
  | 6, 3, 1 => 0x2a8740c05060058581b0e0200214612818101f088cd83606043e0023360d81811170087d858950301418016163f00c080600584a8e0e104021f6128700c870400583a1b03030027f60d818fc0c1a07d8580604030031661601806050600584a06060043e98604030021f0a079a2a080610002146
  | 6, 3, 2 => 0x4a94018940f94583695208307e1f61281818013d85584a8e208307e1f612818100c8387d8382b03100021561286c0c080602d84a06060042a3660d818e240008558360806044283c6030201801329458741b0e018100160d81818340fa85a303703020021f60d820180b008519848e20830021f6
  | 6, 3, 3 => 0xd818107c088cd83606040300273615818021f0a8cd8361c03022361f61609438060b8058361c110203e1161606c0c080602d836060c8043e3360e86c0c5b0600580c08064683e1e60d9dc0c081087d8361c03020803f60e86c100c008f98360c0087dda14612818d00c2000583606040043f196
  | 6, 3, 4 => 0xda10181f08a0d83a1b0e018a0016164780c05060058360620830803f60d8181801328558591d030201801603038100c008f184a0c0087cf41460e9e0100c00c7183632060043e14603030021f00079836060403016116128706a060400583a1b03020840161606c38060404583669060043e146
  | 6, 3, 5 => 0x1287418010a85180c085d07c225160d81818010f9fd83606348303e116031a00a0c0087d8d60e34830021f60d818100c8f98984a50060043e1460d870102a0085180c080087d1233612818182d0f85584a06780201801612870021f0a8518ee3703020021f6160943806028058f00604030023c6
  | 6, 3, 6 => 0x30208001199458361c032003ea161287438060427184a06061000200625018100c008f183606908308001612818181f089e98588203020180160e01832010f94583606190303e116408700c080087d8368e208319a0160e01811200087d8581b031a01801612a1c0a0c0085184a24033ac021f6
  | 6, 3, 7 => 0xd81818010205583a1b04818100160d818100c058d9a461d0302018016128701c080f8458369903014180164a831281f0a9459a606040043e3360e020021f0a18d8369534831281f60d8700c08910058361c03020541160d871b4086f80583a810302018016128700c1f0885583a78060042a146
  | 6, 3, 8 => 0x1602018010a07983606200042a3360d8700c080fc958360806490021462a86ca80c008558d62c07020180160d81960010f8cd8002c0e0180a015160706e06040058580634030021e60d819741f0885584a064381418116358740c05060058369519031281f6128740c0c088558361c030043e7a6
  | 6, 3, 9 => 0x12819920c0087d8360806044081460d0700c080087d8560604004f83360e818a80506005836064224c021f60e018101f0898d84a1c0308c101f6300700c080f845836060623c032860d8700c0800c9d8380604100021e60d8700c089300580c0806004c41e6160181c17060058361c0302002d06
  | 6, 3, 10 => 0x240700c080f845836db280043e1460da34184000851836030610002156162b40c080600580c0885900025160d87010940fa15836060b830023c603020021f198798580607014180160e018021f448558901c031c0021f60d8700c010fadd8361706100021460d904184000aed83806040043f296
  | 6, 3, 11 => 0xe01880010a94584a0604030032f6160940c750403180c0c009882a516160940c0c00cb98361c034b4021f60d81418400085183a1b0e02022146960dc0c080087d83a1b04031288560d81a56010fca9856060410054016160940608060458581b01820189c60d82018010a0d98580604030221e6
  | 6, 3, 12 => 0x128182e0c008d99841c03020021f61606c380304005836066d9403e116128700c089887d836064683080116160940c0c00a4984a06388043e1562a894a80806005838080f84512146031a018010fc598581b13018100161290c10010f851836060b83080116031401840009458361c030203f306
  | 6, 3, 13 => 0x610740c0806005836084f0043e1460d870fc224007d83606450200262612ccc0c080087d84a1c030207e1f60d8900d060087d8361c034c8800160da54100c1887d80c010f85466516300700c390087d8360604030223660e0ac0c081500584a0604100023360d81a1640008558360d0403080016
  | 6, 3, 14 => 0x3030021f3d07984a06208307e1f60d818100c200118361c11020800160d818100c05cd5858254710418016128199e0c0087d836956d941281f61290c0c080f84584a060283002366128740c08060fd8580802830021460db94a00c4a07d836061e8303e1162706c100c0085183806040043f346
  | 6, 3, 15 => 0xe01810010fcdd8580604014181161606c0c08210058360c009c82a1460d81810010fb0d80c50060043e1e60d88810010f8cd80c0c638042a5160da10184000a0d838060087c2a1e61d1803806040058580602830023661606c0c5b060058361c380043e1469b0700c080087d8581b04030023e6
  | 6, 4, 0 => 0xd87010010fce984a0606100027a60d818640c200058361c031c03e11616094ac080600584a06028305a1f6128700a010f8518580687820180160d8700c086680580c8702830021e60e81818010a8798360604006721f60d8181064009898380e040043e1e61606c0c08008cd836060403270626
  | 6, 4, 1 => 0xd87010210f8518581b0302018e060d820021f5105184a1c0481810016128700c40008558368e20830801160d9a018010f85195808060043e1461281818013105585825060042a146128740a0c008518000602830023650d9240c082000584a08064ec3e1460d87010010fb3183a600302002336
  | 6, 4, 2 => 0xd818102a008cd8360c0087d7a1460d818b60c008d9836450e018100160d820021f9f85184a060087c2a33612a64100c008518100c20044285160d8727c080087d836e511031001f603020027c1994580c085d4f43e116128700c050f84584a1b0481810016128701c08200058361c03020033c6
  | 6, 4, 3 => 0xd8181042008d984a0604030163c634030021f0a0798361ca0020021f60d818101f08a898581b03022160161600c100c008798d62c03014180162d204100c0085183a1b0e0182e0161283810010f8cd8582503030221561606c0c0c4e05584a1d03014181161606c1206040058360c00854283c6
  | 6, 4, 4 => 0x12a640c08060458361c110043e1560e9280c080600583632062503e856128740c08060119ec06040043e3360d81810010fc2580c0c0087c2a1e61606c0c0c009e984a41060043ebb60db200c080087d838060410002636300700c082000583837040043e1460d8700d050087d83606758043f416
  | 6, 4, 5 => 0x360604030813861606c3806008558001d02830021450d80c2e0c2000583606009f02a336
  | 7, 0, 0 => 0x1607436060b83002e000da38440c0087d8521b0302018c700b8940c6804030021f70e86c0c54060042ae1b04030033b0f851c002502830021f0a3094361c03014021f70d820181f088510af180d8700c080f845c369528030021f0a3800c006040043e3360007056080087c28c1b0e01832080087dc360c0087c2a1445b8940c08208303e117
  | 7, 0, 1 => 0xda3838060410002f440da54100c4a07dc36e51102018010fb86d1c0604030026271606c0c7e0403002e00128181840008558368e4a90418010fbab40c08060043e157160943606060042ae250302018010fb31c361c030203e11a1b86d2a08062503e15712a380c7e060043ee1b3b87010010f851c00ad04030021f0a307437420302018017
  | 7, 0, 2 => 0xda380c08061007ee1b0e018104000989c36b40302018010fb894369903020180170303002940f854a2e9504030021f0a145c4a068002018010fb86cee1c031c0021f7000940c050607c22c6b128700c080087ddf41d0d818100c00b890382b03020021f7a22b40c08060043ee250302018010fa15c369503140181f08b800382b030203e116
  | 7, 0, 3 => 0x6c3806028043ec1d0d818100c00811c361c1b81810010fb9f44a0602830021f7000b04a1c0302002c1b031a018010f879cd61b03030021f0ab86d200806100021470da380c410610002e1b03020180b008f1cd6250e818100c00b86d1c06040043e3370d818100c0f8468ce0014ab40c0806005a8a250302018010fb86cee1c030203e117
  | 7, 0, 4 => 0x6c100c0098828cb40302018010f879c3695060043e150a3d203a1b0302018017000b03606060042ac25031f818010f855caa1d0d950100c00b8940c08060043ec17128740c540403002e9503020181f08945c0c0806100021428b86c100c0087c281e70d81818010f854fee0003020ec010f9458361c03020021fa3b9ac360e04030021f7
  | 7, 0, 5 => 0xe0ac0c08009103ee8e0e01810010f945c3a1b032c0100c00b86c0c0e02830021f70da380c080631c02e2c128181c0806005c0025031a418010fb06c380604100021571282018010f85106e000d81810010f9bd8006704030021f0a3000361c03020023c60d818100c009882ae1b03240100c20045c001b0e02080010a306c380658020021f7
  | 7, 0, 6 => 0xd8700c080087d16e000d8700c08200459341b04030021f0a3894360806100021470da540c0c0f8442ae1b03020021f0a8cdc367504030021f0a3874361c03020023370d81818400085428e000d9dc0c082207d83a1b4a818100c4e380036063b0043e156a206c38060410002e5f1606c0c0806005c001b4c818100c00b51036060403002627
  | 7, 0, 7 => 0xd818100c0087e94e1d0d818100c00a2dc581b0302018011e3874361c4a818100171606c100c2000428e1b04030021f0a2edcf01b0403080010a3800a41c03020021f6358181c08060043ef440d81810010f8cdc4a0602830021f0f386c0c84040303e117000940c8a040043ec1b120700c0820005cd6250302018010fb86d914903020021f7
  | 7, 0, 8 => 0xd8700c080087d06f4b0d8700c080087dd341b03020181f08b9dc382b03020021f712a54100c0087c28e1b031d4100c0f845c36060403002111e386c4806040043e3373e86c38060410002e1b0e1f810010f851c0c0820830021f0f380036060407c223363e86c0c0806004c4e000da3838410087d8368e0e018021f0ab818100c0087c281e7
  | 7, 0, 9 => 0x160940c08060046cf440d818100c63805c360604031181f08b874374d03020180174d0940c05060043ee7d0d81810010f8cdc581b03020184008b86c0c080607c22bb70d818100c2000698e000e020021f0a14583606040318e010ab8010208060043e1460e86cfc080600428e000d9f818800f8518002c03038100c00b00036080631c02146
  | 7, 0, 10 => 0xda38820c0087c22e000e018101f0894583a1b031f8100c08b86db40604030026278c06c38060410002e1b0302002800f8cde9c1b0e01810010fb8000c05060043e1e62a86c0c080600478e1b6401810930087dc4a0604104184000b81818010f854285170006c38350302002c1b0e01810406f805c4a060403080010a386c38063f0203e117
  | 7, 0, 11 => 0xd81810012207c66e1b04032a0010f851c100c0087c221428b86c0c8a040043ea2700074360c0085428d180d81810010f8cdc4a8e0e01810010fb818100c0f8469e5170006c0c900623c02c1b060043e1589851cd625031a418010fb8003650060043e1461609436060b83002e000d870021f0a8518481c03020021f28b86c38da0302080017
  | 7, 0, 12 => 0xd89038060087c2ae2547018820c0087dc001b0e0183e110ab001340602830021f6000940c050610002c250d830021f0a851c58250d8180a0c00b8951c06040307e1f70da540c500610002e250ea380c0806005c001c15818104000b06c0c08062303e857000940c08060046cc1b0354410760087dc001b12019d6010fb3091c0604030021f7
  | 7, 0, 13 => 0xd830021f0885428e1b031c4021f0ac4dc001d0d81818110ab074360806005381470d818181f08d3c2ae1b03021741f08d3dc002b03020021f19b3e8581b03020180170d82018010fa8428e780d830021f0a851c36770e018104000b801ea1c03020021f60db94100c0087c28e1b030303e110ac4dc001b03140181f08b0b036060403002147
  | 7, 0, 14 => 0x9438080087c28c1b47020181f08851c361c043ac021f0a38700c08009103e5170d81844080607c22e000da54a00c4a07d800060607c22890ab06cee06040043e337000b036060b83002c6b0d8180a0c0087dc3606361f810010fb8940c08060043e7a71286c0c0c0f8442ae1b030c8100c0087dcd62c12818100c00b9f4361c030043e157
  | 7, 0, 15 => 0xda380c080633402e25031f80a0c0087de88250e01810010fbd503606040303e117a9ab40c08060043ee0012874100c008518382b031f810010fb86c0c080607c22a170db940c080607c22e1b03030021f0ad31c4a1c03020021f0ab8015806060043e156a90943a060403002e2c0e86c0c0806271c3a1b0403002141e3a540c080610002517
  | 7, 1, 0 => 0xdd58100c0087c28e1b3f030021f0a20de301b0e018021f0ab86dca9504031281f70009438060407c22c000d8700c087c00584a0e04030021f0a386c3806043ac3e1170d818100c200043ce2c0e86c380604005c001d3c02018010a306c3806041011e0174a818a00c0087ca2f5512818100c0087dc4a06060043e150a3800581b0301418016
  | 7, 1, 1 => 0x6c0c085d07c22c1b03210100c20005c00250e818100c08b06c0c5404030023c70e86c0c080600566e000d818100c008118ee1c03020021f28b8012a08062503e516129e0100c0087c28e1bab818100c20005c3a1b0e018100108b86d2a0606100021570e86c0c080604478e1b0e01802440f855c4a240e01810010fb87436060403016017
  | 7, 1, 2 => 0x12818100c0087e98e1b0302018010fbc9c0025031a018010fb06c0c7504030800170006c0c082000466c2503038100c0f845c001c15818021f0ab2540c08060043e1e70d818100c008f26ae000d818e2010f855836080607c22150a3800aa1b2a020180160db680c080637c02e000d8700c190087d8fa250e01810010fb8b036030403080017
  | 7, 1, 3 => 0xd82018011f87c28e1b03020184046005c4a08060043e146638003806040043e8960d81818e90087c2ae1b03020184000aedc360604030021f893819200806100025170d81a56080087c66e1b3b8700c010f855c00ad03030021f0ab1543a1b0e018100170e86c0d580403002e000da5418940f855a881b040303e110a3a6836060403080017
  | 7, 1, 4 => 0xd818fc080087c66e250e01810010f879c361c030203e110a386c0c08062503e8570da380c75060043ee000e01810400094583695030c818010fb8000c0806004c45163e86c100c0f84428e9503030021f0a945c3695031a418010fb86c3806040043ed570d8700c7e0410002f18128700c080087dc36063f020180131380036030403080016
  | 7, 1, 5 => 0x129dc3806040043ee000d8700cb00087d8368e0e018fc010fb9803806040043e3370d81818010f8543ce1b4a81914080087dc0006040043e3328b0943a0604030021e70e86c0c080604428e000d818110b2000584a950314018010fb8004a06060043e0060d830021f0aba028e1b640700c080087dc361c03020821f08b86c0c900610002157
  | 7, 1, 6 => 0xe86d1c063f03002e250d81418010f851c581b4a818100c00b8b04a8e03020180170d81818400085626e000d818a00c2000580c08060043ebb28b86c0c84060043e1570d8700c08008843ee1b4a888100c0087dc581b0300c100c00b9803606040043e3370006c3806200042ac000d8181801310558360604030021facb818100c0f84512147
  | 7, 1, 7 => 0x1286c0c0c200042ae000e01810010f879836063f031001f50b874360604030028574d0943a060403002e1b0e01810700087dc36e5031f818800fb80036060087c2a3360e018fc080087ca2e1b0e018101f08d1dc36063f08818800fb874360604030220470d8700c080087d0ae9a128700c080087dc368e031f8183f0fb8003a1b032c018016
  | 7, 1, 8 => 0xd818100c2000542e1b03030021f0aaedc3684040303e110a38003a0604030021e61286c0c050607c22e1b72818100c20005cd62504030021f0a386c38080087c288b70d8700c086b0043ee1b47018100c008f1c360604005281f19b8940c9004030800170e86c0c08060046ce1b47020184000851c360611020184000b8000c080631c02516
  | 7, 1, 9 => 0xd8700c087590002e000d81818c700855800250302018013130005825040300214616094361c0302002e254a81818010f855c0c0e04030021f0f386eb60604030800170d8700c7e0087c2ae1b03568100c20005c3a1b04030021445b894380604014021f70d82018400098828e1b0303118010f855c581b0303080010ab8003641060043ebb6
  | 7, 1, 10 => 0xae06c0c083b0043ee1b0321018014007dcd62503020181f08b86d2a066d940021f70d818d008060043ee2503210100c0087dc001c030043e1528b0940c05060043e14712a541c08060043ee2c12818100c00855c3608060043f470a386c38080087c288370009438060410002c1b72818a00c0087dc368e03020184008b8003605060043e146
  | 7, 1, 11 => 0x6c100c0085078c25031d4100c0087dc360604030021f5f38b0360648020180170da380c0c0087d42e1b5802018010f851c002503020021f19b06c100c2000428a670d81810eb0087c66e1b120700c7e0087dc3608062303e110a3d48360604030023c70d818100c0087d98f44160940c0806005c360604030021f9d386c0c0c200042b5d7
  | 7, 1, 12 => 0x960943806040043ee1b8a01818010f855d1c08060043e1428b86cee1c03020881f70d8700c080087dd0e1b03020184000ca1c4a0607020184000b8003606028303e1160d819600c0087d7ae6b0d8700c080087dc002c12818100c08b06c0c08060043ebd70d82018400085428e001606c0c08062718360604030021f42ba684a0604030021f7
  | 7, 1, 13 => 0xd8700c080087e82e250e018fc080087dc001b03020027c19b1f4582503020180170006c10930087c28c000d87044080087d84a060403118010fb818100c0087d425170da383806758043ee000302018010f8798be1b03020184000bb940c08060043e51712818100c0087d76e1b0e01810010fd79e881b0403080010a3818d008060043e1e7
  | 7, 1, 14 => 0x128740c7e0403002e000da1018010fa0d83a1b03020180170386c38060407c223370d8729206040043ee520d8700c080087dc361c03020021f95386c0c0806100221570006c0c080604478c000d818100c05805837400302018010fb81818010f8442a5170d8700c014a07c2ae000d8201840088518361c4a820021f0a3800581b0e01810016
  | 7, 1, 15 => 0xd818104106004c4e1b0e2540c080f845c581b03038100c00b86c0c8a040043e1170d8700c082000428e1d0d818100c00cd5c3606060043e1550b86c0c0806004c41470db940c0c0087c2ae7d0d820184000851e881b03020184008b86d1c0c0087c2a1470d818440c0087c2ae1d0d81818014a055c3a1b4a82018010a3a380c080607c22517
  | 7, 2, 0 => 0xd819080c0087d76e250343c0a0c0087dc00250e018021f0ab000368e208303e1160da380c0c0f8442ae0604030021f0f305c3a1b4a818100c08b800360806004ca14636874361c0302002e001281818010f9e98001d0d818107600b000360619030021f64086c100c0087c28e1b0e018104120005cce0604030021f0a387436060600538157
  | 7, 2, 1 => 0x943a06060042ac247a8700c080087de9c1b04030021f0a386c0c05060043e1e70d818100c0f84506e00128701c080087d858250302018010f386c100c2037c021470d818640c0087d0ae2503030021f0ac4dc00250314018010fb1f4360604030801170d81810410087c66e000d8700c081500583a1b0303002151e386cfc080607c22147
  | 7, 2, 2 => 0x700c080087cc6c2572818100c0087dc00600e01810010fb154581b03020180170da54100c0087c28e250303818010f855c4a8e04030021f0a38940c2204030021f70d8903806758043ee1b471f8440c0087dc521d0d818100c00b86c0c08060043e7f70e86d1c1c0302002e1b6d020184000851c00080607c221428b0004a064381418016
  | 7, 2, 3 => 0xe86c0c080600638e0604030023f0f945c382b03020021f19b800360c0f8442a1460da10100c2000428e250d8180a0c20005c36da03020184008ba68582503020180170006c100c4607d16c810302018010f851c581b0305c184000bd383606040303e1170d818fc0c4007c28e6b0302018010f879c4a1b0302018011b38940c08060043ea17
  | 7, 2, 4 => 0xd81abe08060043ee1c15a540c080087dcfa1b060043e150a38003a1b0e02002146000b04a030403002c1b0e01810500087dc4a430303810010fb8b04a060405c180177d06c0c080610002e250e818100c008f1c002c0302018010f35483a1b0e01810017001203806040043ec2547018100c0f845c4a1c03021d6010fb8b036060403002367
  | 7, 2, 5 => 0xe86c0c0c0085428e1b04030808c00851c001b03234184000b094100c0087c2a1470d81818011f87c2ae2c12818100506005c360628030021f0a380036060b830800161286c38080087c28e1b0302018010fbd1cd61b031a418010fb8952a0602830021f70d8700c010f85428e257e018100c0087dcd62503020184000b80036060403022046
  | 7, 2, 6 => 0x94100c0f84428c1b120700c410087dc001b04031f0010a3094361c030203e1171607436080600428e1b0302018011e2a1c3608061011e010a386c38080087c221470e86c481c0302002e000d8180a0c200058fa1b030303e110ab8003a1b0e018101160d8700c080f8469ee1b0302018a720005e882504030021f0a380036060403002366
  | 7, 2, 7 => 0xd819140800c0c3ee7d1282018010f851c369503030021f3fb86d1c41060043ebb7a20940c080607c22e6b1606c0c0806005c36063f030021f5db8963c0602830021f70dd883806040043ee1d0d820180108851c361c03020021fb0b8940c080607c22157000700c080f84512c25b0018100c0087dc00252181810010fb074360604030234f7
  | 7, 2, 8 => 0xda540c0806004c4e0604030800131145c581b03150100c00b87437630302018017410940c08060043ee2c12818fc0806005c3684060043e150a3894360634030021f7128700c08208043ee2c0e86c0c0806045c002c030200a0c00b0943806040043e1470013836060403002c1b4a818a00c4a07dd1c0604030800128b86c38060410002337
  | 7, 2, 9 => 0xd818100c0f84626e000d81818013905584ab40302018010fb874361c03020024470002018010fa2428c1b47019600c0087dc360659020184000b9f44a06040303e1170d81a088a040043ef550d818100c0087dd5a1b03030021f0ab800361c031c0021f62a87436080600428e000d818100c00abd8361c4a818104000b8943a060403002147
  | 7, 2, 10 => 0xd8181840009882ae6b12838100c0087dcaa1d0d818100c08b8004a1c03014021f60d830021f0a85176e250e0dc0c080087dc4a0634030021f0f386c389503140021f70d818fc080600478e6b1281818010f855c367e0403080010a386d2a06040043e3370d8700d06040043ee254c8181c0806005c001b47104184000b06d1c060610002157
  | 7, 2, 11 => 0x3c06c0c080607c22e000d81810010fa898001b031a018010fb000582503030021560e01810010f8cca2e00128740c050600583608208303e110a386c0c0e040303e11747018100c0087c3ce00568700c080087d84a08060043e140f3874369503140180170006c3895042503ec000403080010a1458360c460043e150a38196008060043e517
  | 7, 2, 12 => 0xd82018010f85198e1c4a81810010f945c3608060043e149d380036b0060043e1460da38fc0c0087c28e1b4203002800f851e9c1b03020184000b8940c0e02830021f70da540c0c4a07c2ae254a818fc080607dc4a8404030021f0a3800361c03020421f60e86cee1c0302002e00568740c080600583606b202018011e38003a1b4a82018946
  | 7, 2, 13 => 0xd8700c900410002e1b03240100c00989c36e54710418010fb86c0c0304030800170006c0c0c0085478c1c1581810010f845c001b03030021f5eb000360c200042a14612818100c0f8443ce1b54818100c008f1c001b03020021f9fb06c0cb0060043e1572f8b04a060403002e0012a640c080600580c08060043e8b28b8000c080610022516
  | 7, 2, 14 => 0x6c0c6c040043ec0035838100c0087d8fc08060043e1428b86c487703020021f70d820181f08d1c28e1d0d818100c00d99c001c1b81810010fb06c0c0c0087e26e870007436260302002c00031a018010f879a881b032c018010fb86c0c0806004c56570d8700c010f85466e2547018100c20005c3608060043e1442ba684a08060043e147
  | 7, 2, 15 => 0xd818100c00a7078e000d8700c080098983606060043e1545b800360606100221560006c0c08388043ec1b0e2540c010f855c00000e8180a0c00a818100c0087c2a1e712820188c0087c28e1b47018fc0c0f845c0008060043e140f306c3806040043e1e70da2038060410002e001486c0c08060058361c03020021fa1b86c0c0806005283c7
  | 7, 3, 0 => 0xd818100c748043ee1b47088100c0087dc0006040303e110f306c0c08060043f6773e86c0c0c200042ae1b3f030021f0a851c0c0806101be0128b8941005060043e1470e86c0c08060058ae063f020181f08945c3a1b4a81818010ab800ce1c03020021f6a2018100c0087c3ce1b03020181f08a15d342503020181f08b86c0c080607c22be7
  | 7, 3, 1 => 0xdda00c080607c22e2503020184000855c0025031d4100c0fb0004a0604030023c600030021f0a850a2c1b4a82018940fa15d341b0e01810010fbb680c08061000251700094100c2000428c250d8700c0820005c361c031d410010fb8b0368e03020180171286c0c0806004c4e1b4a81818010faddc58250d82018010a38b03a1b0182018017
  | 7, 3, 2 => 0xe86c0c080600576e2c1286c0c0806045c360606101be010ab86d1c06041d8021f70d818fc0c0f8442ae250d81810010f8cdc4a0604014181f08bd104a0604030800170e86c0c540403022e2c0d8700c0820005c4a06060043e153d386c3806040043ebb73e818100c0087c3ce2c0d818100c00989c4a1c03020021f19b8003a1b0302002336
  | 7, 3, 3 => 0xd8700c08009f066e1d0d8700c7e04005c001b0e018fc800fb06c0c41060043ebb70d81810010f8cdaae1b6d018184000855c001b0e01810c700b0003a1b018201801600018181f08854a2c000d81818010f9fd83608060043ee80a386c100c0f844288370006d14080087c28c250e2540c080087dcd61b04030021f0a386c0c0c0f8442aa17
  | 7, 3, 4 => 0xda541c08060043ee1b4710418011f87dc3606040320e010fbb84360604030021f7160940c080600428e1b06005281f0a851cfa2503020184000b800581b0403002146129f8100c0087c28e0012a38820c0087d84a8e03030021f0ab8004a064382018016128752a060403002e1b03020021f088cdc001b0e018108600b548581b0302018017
  | 7, 3, 5 => 0xb04a060b83002c6b128180a0c0087dc001b041d8021f0a3074360806004291c70d8700d2b040043ee1b0e018104015005c3606040300262b53b88360604030021f70006c0c8a0407c22cfa160940c0806005c3a1bb4818100c00b8b04a0604104180173586c0c080607c22e1ba482018010f851c360604030800189b86c0c05060043e147
  | 7, 3, 6 => 0xa70940c08060043ef2c0d8700c080087dc3806040043e1128b8943606060043e7a700074361c030042ace60d818100c0087dcd61b4a82018940fb86c104106100021470d8181c080610002e1b0e01810010fad5c36060403002141e386d2a080607c22147000b036060403022c1b0e018021f0ac4dc3606041d8021f0ab800361c03140021f6
  | 7, 3, 7 => 0x12818100c200043ce1b728700c080087dc36060403080110a3894361c07020021f70d81810930087c28e1b4707010010f851c368e030213c010fb8004a0c0087c2a1461286c38060087c2ae00160940c050600584ada03020184000b86c0c0c008b43e157000683806040043ec1b0302018010faedcf01b03020184000bd103606041d8021f7
  | 7, 3, 8 => 0xd8712a06041103ee1d0d818100c00a85c36e503020183f0fb8003606062003ea16000943a060403138c1d0db940c0806005c361c030043e110ab86c100c00db03e1470d82018a72000428e1d0d8700c0800a71c3a1b4702018010a386c100c00dac3e1470d81810d60087c66e1b03020820c20045c361c03020021f50ba680c08060043e1e7
  | 7, 3, 9 => 0x12818100c0087c0ee1b03020184000da9c581b6d018100c00b8743606b2020180170006c0c0c0087cf4c1d0d8700c08008f1c3a1b0303002110ab980361c03020021f70da3838060407c22e1b47018fc0c20005c581b0302018df00b80036da04031be016000940c0c0f8442ac000d8f418010f8518581d0d81818010ab86c0d5f040303e117
  | 7, 3, 10 => 0xa907436080600428e1b0e01846080087dcfa250702018010fb86c0c080610002367031f8100c20004a2e1b47018820c0f845c0000160180a0c00a8963c0604030021f7030200a0c0087c3ce1b03020180132851cfa2503030021f0ab86c0c0806100028574d0940c080610002e001287438060400583a1b47018100c08b8940c08060043ef27
  | 7, 3, 11 => 0xa206c38080087c28e550e86c0c0c00855ea61b032c018010fba084a08060043e147a986c0c08060043ee2c1286c060806005c360828030021f0a3894380607020021f700018100c200043cc1b03030021fa7855d1c06040303e1144b8940c08060043f1270006c380e040043ec1b0e020021f0a851c581b0302018010f387436a90302018017
  | 7, 3, 12 => 0xd818fc0c200042ae780d81818010f855ea41d0d818100c08b86c481c040043e1471281810050610002e1b72818100c0087dcbe1d0d818100c00b86c0d6e040318e0170e86c0d6d0403002e000d870101f088518001b04031281f42b06c0c0e060043e1570da38100c0087c28e250e8181c0806005c360628030021f42b818100c0f84428517
  | 7, 3, 13 => 0x18184000854a2c1b6d0191a0c20005c360806100021441bd10361c030203e1170d81810010f8ce54e000e86c100c088518000658030021f28b268581b03020180170d820181f08d3c28e8e031f818010f945c368e030303e11a3b8000c08060043eef60d81810500607c22e1b4a819b6080087dc360604030021f50b86c38060407c22157
  | 7, 3, 14 => 0xda541050062503ee1b120700c080f845c002c0d80c100c00b06c387e11020021f712818100c0087e26e77240700c080087dc3a1b0e0d40c0800b800100c0f84512146031f8100c0087c3ce0604030021f42945c4a1b2181810010fb800fa0e04030021f60d8700c0800cc43ee250d820181f08851c4a06060043e150f386c0c0c0f8442a147
  | 7, 3, 15 => 0xd818100c2000614e55128740c0806005c001b03228104000b0003a0607020180160da540c05060043ee1b7e018100c0087dcd61b03020184000b8951c0602830021f70006c0c085d0043ec2c12a540c0806005c361c04005001f0a3dbc360604030800173c06c100c0f84428e8e0e0ac0c080087dc58250300c100c00b86c3806040047e1f7
  | 7, 4, 0 => 0xda54100c2000428e1b03020181f08d31c4a780302018010fb86c3808009103e1470d81818010f8550ae9a1281818010f855e301b0e020021f0a38941041060043e1470d818820c008fc3ee000d8700c08009f18001d3c018100c00b2b51c0604030021f704030021f0a22ca2e1b47254100c4a07dcfa1b0e018101f08b874360604030023f7
  | 7, 4, 1 => 0x4a06040303e110a386c0c08063e0021470dd800c08060043ee000d90c0c080087d83a1bb8818100c00b86c0d7004030800170001818010f8543cc1b120700c081087dc361c030043e15af380036c803020021f60302018010f87a2ce1b4a818100c008f1cd61b0314018010fb86c38060087c2ae87
  | 8, 0, 0 => 0x6d1c060403080017002b4360604030021f70006d0808060043e14700094360602830021f70d8181041060043e1180da380c08060043ebb80d818100c0087c221480006c0c0c0087c2ae871286c0c08060043e148001f43606040303e11700074360604030021470006c100c00a003e1470006c380604104021f70006c3806040043e147001f43608060043e147005103606040303e117
  | 8, 0, 1 => 0x36060424c021f60051036060403080017002380c08060043e5170006c3806040043e3370006c0c0806100021570db951c0604030021f800000360604030023c600000360806100021460006c0cb004030021f70da380c7e04030021f80006d2a0604031281f700000360602830021f600000582503020180160006c100c460043e1470006c0c080610002627001ac4a0604030021f7
  | 8, 0, 2 => 0x360c0087c2a1460006db4060403080017000000c080607c2251600538360604030021f70006c0c0806101be0170006c0c7e040303e11700000100c0087c285160da380c0806005281f81286d2a0604030021f8001f4360604030800170006cfc08060043e14700000368e20830021f60006d1c06060043e157000743695030201801700000360604030801160006c389503020021f7
  | 8, 0, 3 => 0xda380c08060043e1480006c3806040043e117005104a0604030021f7000940c08060043e157000004a08060043e14600094361c03020021f7001f43606060043e157000003a1b0e018100160000036060607c22156a206c0c0806005281f80da540c08060043e8580d818100c00a503e1580da380c08060047e1f80006c100c00a503e147000951c0604030021f73e86c0c7e04030021f8
  | 8, 0, 4 => 0x1e0360604030021f70006c1041060043e1470006c0c0e04030021f70d818100c0087c2a148001543a1b03020180170006c0c08060043f4f70006c0c08060043f137001f44a0604030021f73586d2a0604030021f84d06c0c7e04030021f80007436060403002117000004a06040303e11600000360604031f00161286c0c0e04030021f8000b03a1b03020180170006c0c08061011e017
  | 8, 0, 5 => 0x6c0c080607c234770d818fc08060043ea180d818100c00a003e1480006c0c08060043e857002684a0604030021f70db940c7e04030021f80d818fc2204030021f8000003606061000215600000360658030021f60006d1c063f030021f70006c0c08208303e117000940c08060043e1e70006c0c080607c22147000000c080610002516a206c0c08060043e1480006c0c7e0403080017
  | 8, 0, 6 => 0x1ac360604030021f700018100c00a503e517000000c0c0087c2a5160006c100c0087c28837000004a0604030800160da392a0604030021f8000b04a1b03020180170006c0c7e060043e157000940c0802830021f70007436062a020180170da540c0828030021f8a706d1c0604030021f835894360604030021f80006c100c0087c288b7000000c08060043e1e600018fc08060043e517
  | 8, 0, 7 => 0x6d1c1c03020021f73e86d2a0604030021f8000004a06060043e1560006c0c082083080017a71f4360604030021f80006d2a06040303e1170006c0c080610002147000003606041d8021f6a206d2a0604030021f80006e920604030021f70da540c08060043e1580006c0c0c00a503e1570006d2a08060043e14700000581b0302018016000940c7e04030021f700000360645020021f6
  | 8, 0, 8 => 0x1e03608060043e1470006c481c03020021f700000361c030203e116000943608060043e1470006c0c0c0087c2a14700510361c03020021f7000003a1b04030021460006c3806040043e157005483a1b030201801700000361c040043e1460da380c08060043e11800018100c0087c285170d818fc08060043e1481286d1c0604030021f80006d1c0620830021f700074368e0302018017
  | 8, 0, 9 => 0x3e86c0c08060043e1180006d2a0604030800170006c380604004881f700460361c03020021f7000940c0820830021f7000940c08060043e1470006c380604005001f70006c0c08060043f4c7a206c0c08060043e118000000c080607c22896000943606040303e1170d818100c0087c22158001f4361c03020021f70006c100c0087c22147000003a1b03020181160006c0c080607c234f7
  | 8, 0, 10 => 0x361c030208001600000360604030026260006d2a06060043e1570006c0c08060043e1e70006c0c9004030800174d094360604030021f8002540c08060043e5170db952a0604030021f80da540c7e04030021f80006cee1c03020021f7000015a0604030021f61286c0c08060043e1e800000369504031281f6000004a0602830021f60006d2a0628030021f700000382b03020021f6
  | 8, 0, 11 => 0x7436063f020180170000036063f031001f6000003606040318e0160d818100c0087c288b8000952a0604030021f70006c38063f020021f70006c0c0806230021f7000b0360604030800170006c0c08060043ebb7359f4360604030021f800268360604030021f700094360604030800170006c0c7504030021f7000003606040043e33600000ce0604030021f60006c0c8404030021f7
  | 8, 0, 12 => 0x6c0c08060043ea170006dca0604030021f70da540c08060043e1480006d1c08060043e1470006c0c2204030021f70007436060403002947000943606060043e15700018100c0087c225170006c380604005281f7000003a1b03030021560006c0c0c0087c2b13700000360628030021f600000361c030043e1560d818100c0087c288381286c0c7e04030021f8000003806040043e516
  | 8, 0, 13 => 0x6c0c080607c221570000036080607c22146005103608060043e147000940c0e04030021f70006c100c0087c2a1473e86d1c0604030021f8000004a1d030201801600074360604030023c7000004a1c03020021f60006d1c06040303e1170006c3806043ac021f70006c0c0c0087c2215700074360604030029c70da540c0820830021f8
  | 9, 0, 0 => 0x6c0c080610002c1b0302018014007dcfa1b0302018010fb8003606040303e116a206c0c08060043ee1b0302018010f855c001b04030021f0a306d1c0604030021f70d818100c0087c22e250d818100c0087dc001d0d818100c00b000361c03020021f60da540c08060043ee1b03020820c0087dc360604030021f0a38004a0604030021f6
  | 9, 0, 1 => 0xd818100c00a503ee000d81818010f8558000604030021f28b06c0c7e04030021f7
  | 10, 0, 0 => 0x360604030021f6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff5fedfffffffc0002bffc0400200ffca0000f660a3fcca03fffca6143ff0000afff01000bc3cad578e3e27d500cd7f0000d67af3fc00d7fffc267d7
  | 0, 1 => 0xffca0000f660a3fc0002804800000ff0000afff01000bc3cad578e3e27d500cd7f0000d67af003ff280003d9828fff2b5fffff99f5c03ff283f03ff828
  | 0, 2 => 0xffca0fc0ffe0a3c3cad578e3e27d5ff0035f03f001f5c03fffd4003fbffdff0035ffff099f5c03fffd4003fbffdff3280ffff29850c003528000019828
  | 0, 3 => 0xccab2ccfed8dd1cc0000003fb426043ffffffffffadd5cfffcad7ffffe67d7fffffff012200403ffffffc04bd9fbc00ffff0fc0fffaf33288933fb626453
  | 0, 4 => 0xfffbbdfffffddfdfffcad7ffffe67d7fffffff012f67ef3fffffffffffffff00ffff0fc0fffaf00000003f000400000cd7f0000d67af00000d57f00047d5
  | 0, 5 => 0xff0000a0120881040300d400034069400cd7f0000000003ffffffffffffffffff2b5f0122004033388d73fb7666d7ffffffffffadd5cffffffffffffffff
  | 0, 6 => 0xfff2b5f012f01e50000000000000000fff2b5ffffa9954fff352bc0ff5996b000d4a00000660a003ff297f03ff9690032805000288504cfbd28ff4b7f928
  | 0, 7 => 0xcd4a0000d660a003fffd4003fbffd00ffca0000fee0a0000000000148a8c00ffca002df661affffffffffebfd7b00ffca00002660a003fffd7fb7ddfbe
  | 0, 8 => 0xcd4a0000d660a003ff283fb7ff86bfffffffffffffffc0300d4000340694fff2b5fe3af89f57c3cad578e3e27d50000000fc001000333bdff3fb77feff
  | 0, 9 => 0xffca0000fee0a3ffffffc04880100cc10809fed2104080335283f035d828331dca30122664a3ffffffc049c8b8cfff2b5fffff99f5fffffffc04880100
  | 0, 10 => 0xf2800fc0f98003fc0002bffc04002ffffffffffadd5cffc0002bffc04002fffffffffffddfdfffffffc04bc07940000000feddffbfc0335283f035d828
  | 0, 11 => 0xfffffffffffffffc03ff297f03ff969fffffff0122004000335fc00021143000ffca0fc0ffe0a3fffffffffffffff00ffca0000f660a3fc0002bffd4ca8e
  | 0, 12 => 0xfffffff012f664a003ff283f03ff828ccef7fcfeddffbffcfcad5f8ebe27d50000000fedd99b5ccc4200c04880100fffffffffffff5efffffffc04899928
  | 0, 13 => 0xf0d4aa1c70760a80000003fb77fefffffffffffffddfdfc3cad57fe3e67d5fffffffffff77efbffffffc04bd9fbc00ffca0fc0f760a003ff283fb7ff86b
  | 0, 14 => 0xffffffffffffffffc3cad578e3e27d500cd7f0fc0d77af000352807001d828ccffffdfedffffff32acf73fb6376f7fff2b5fe3ff89f5c03ff283f03ff828
  | 0, 15 => 0xff0035a03f001a5803fffc3f03ffebcffffffffff21040b32bdbb3fb63fc7bffab3dffff8ddfdffc00d7c0480079400ffca0fc0ffe0a3ffffffc04bfbffd
  | 1, 0 => 0xccffeecfedfff1ef33acf73fb7776f7003280500028850403fffd7f03ffffd00ffca0000fee0a3ffffffc04bfbffdfffffff012f67ef0033528000359828
  | 1, 1 => 0xef4a0fc0dfe0a3ffff2abfffff82a00ef4a0fc0dfe0a003fffd4003fbffd00cd7f0000d67af3c3cad57fe3e67d5ff3280f012200403fffffffffffffff
  | 1, 2 => 0xfcf2b5dffdf99f5c0000003fb426043ffcd7fafffd77af8000000000000000f0ffff5e38fefff7fc00d7c0fc007d7ccaf6ecfed8ff1ef33ffff3fb7ffeff
  | 1, 3 => 0xfffffff012f67ef3c3fffd78e3fbffdffffffffffadd5cc0335fc000211430fffffff0122664a3ffffffff4bfffbcffab2cefff8dd1cffc00d7c0fc00796
  | 1, 4 => 0xccffffdfedfffffc03bdfd00037befdccef7fcfed8dd1cc03fffd4003fbffdccef7fcfeddffbfc3c352a801c1982aff0000f03f00050ffc352abffc1d82a
  | 1, 5 => 0x3354d33012722e33ffffffc04880100fffffff012200403ffffffc04880794fffffff03f201f5ccc4200c04880100ff0000afff532a38000000000000000
  | 1, 6 => 0xff32b5f03f289f5f33bdff3fb77feff0000000000000003fc0002bffc260430000000000522a333000023fb4040023314c2301222242003ff283f03ff828
  | 1, 7 => 0xff0d4aafff0760abfcca02bffca6002ff0035f03f001f5fffffbbbfffffc7b0000355000001f57ffcad7ffffe67d7f0f2b55e38f89f57fc00d7c0fc007d7
  | 1, 8 => 0xccab2ccfed8dd1cffc00d7c0fc007d700cd7f00008450c00335fc3fb75debe000d4a00000660a3ffffffc04bd99280000000fed01000bc3cad57ff7e67d7
  | 1, 9 => 0xffca0fc0ffe1a403ff283fb7ffeffccef6ecfeddff1ec03fffd4003d9fbc00ffca0fc0ffe0a333acf73fb7776f700ffca0fedffe0abfffffffffffffff
  | 1, 10 => 0x335fc000359ebc000d4a00000660a0000000000148a8cfffffff0122664a0000000000148a8c331080301220040332bdbb3fb63fc7b
  | 1, 11 => 0xcc00008fed01000bffffffc04bd9fbc00cd4a0000d660a3fc00d7c0fc007d7f0ffff5ff8fffff7ffbdffbfff7feffffffffffffaddfdf33bdff3fb77feff
  | 1, 12 => 0xffef7fefffdffbffffffffc048a2141ffffffaffffffafbfcca03c04880100fffffff012200403ffffffc0fc80143fffffff012201f540335fc000359c38
  | 1, 13 => 0xfeddffbff33bdff3fb77feffff0035f012001f540000003fb42604300f2800fc0f9800003fffd4003fbffdffcd7fa03fd67af80000d4000000694
  | 1, 14 => 0x30d4a20020660a3ffffffc04bd9fbcfffffff012200403fcca03c0fca21430000000000500a10000000000022041ccab2ccfed8dd1cf33ffff3fb7ffeff
  | 1, 15 => 0xfeddffbffffffffc04bc07940000000feddfe1afffff2a804bd9828ccab2ccfed8dd1cffffffffffffffff00cd7f0000d67af333bdbb3fb77fc7b
  | 2, 0 => 0xcd7f5000d67ff403cad43f03e669400ffca0fc0ffe0a3c3fffd7fe3ffffd00c0350000d01a53ffffffffffe67d7ff0000f03f00050ffc0002bf4804000
  | 2, 1 => 0xffff0000f67af3fffffffffeb7573fffffff012f67ef0cd5308c049c8908fcf2b5dffdf99f5c004200400080100000d4a01c50760a80335fc000359ebc
  | 2, 2 => 0xd4a0fc00760a00000003f0026000fffffff012fefff7fc00d6bffc04696ff0000a03f00000800000000b400043ff0035e03f001b5c003528000019828
  | 2, 3 => 0xddff0000f67af3ffff2abfffdd82affcd7fa012d67af003fffd4002b357100cd7f0000d67af00335fc3f037febc0f0d4aa0070660abffffffffffe67d7
  | 2, 4 => 0xccab2ccfed8ff1ef33bdff3fb7776f7ff3280ffff29850f33bdff3fb77fefffffffff012a454c333bdff3fb7666d700ffca1fc0ffe4a00335fc3fb77feff
  | 2, 5 => 0x54d31000722e33fc00d7c0fc007d7ffc035f03fd01f5ffffffffffffffff00ffca0fc0ffe0a00035280000198280000000fed0fe1accc0000c04800100
  | 2, 6 => 0xfed09810fffffffc048801000000000000522a300035283fb43f86bfff2b5fffaf99f5403ff283f03ff82800cd7f0000d01a53fcca03fffca6143
  | 2, 7 => 0xf0000a1c701000bfc0002bffc04002fff2b5f012200400003528000159aac00cd7f0000d67af003fffc0003fbebc000d4a00000660a0cf35fc804b59ebc
  | 2, 8 => 0x32800fc0298003fcca03fffc84102ffffffffd2f77ef3ffffffff4bff928ff3280ffff29850fff35febfff5debe0000000000000003fc0003fffc04143
  | 2, 9 => 0xff0000afff01000bffffffffffff92affcd7fafff8550c800000000037befdfffffffffffffffc0000000000006d5ffcd4aafffd760abffffffffffffd7b
  | 2, 10 => 0xffef4aafffdfe0a803fffc3f03ffebcfffffffffffffefbfffffffffc84102ffffffffd2ffe4a3ffffffffffffd7bf0ffff5ff8fffff403fffc0003fbebc
  | 2, 11 => 0xffffcaafffffe0abfc00d7c0fc007d7cc0035c02d001b5ffffffff8ebe27d5ffffffeffffffbff33bdff3fb77feff000000500000050403fffc3f02b7430
  | 2, 12 => 0x32b55000289f54000000000000284001080000020000003ff283f03ffaacffcd7fafff8550cbfffffffffffffff00000000000660a3ffff2abf4bff828
  | 2, 13 => 0xffffffffff21040b33ffbb3fb7ffc7b00ffff0fc0fff0e003ff280003fb82800cd7f0000d67af0cc0000804800000ffffcaafffffe0abfcca02bffca6002
  | 2, 14 => 0xffffcaafffadc08b33ff2a3fb7ff82a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3cff25b39e7fffff0c03fff18600aaffc00d80c60002a8cf03e40007003fffc300da4c61803c3c0c030830060055cc3f04a4c618f15400ffc9fce7fff
  | 0, 1 => 0xaaffc00fdbfe2703fff0c0369318600fffc300ffffe3f03c3c0c038e3e07c055cc3f06fffe3ff2abf000360318000fffc300da4c61802abff003f03ff800
  | 0, 2 => 0xaaffc00d80c7c003c3c0c038e30060055003ff03f001ffc000f3fc000e79ff55003ff02401d8fc000f3fc96ce79ffaa33c0fb5b39e70c000f3fc96ce79ff
  | 0, 3 => 0xccab2ccda485d0cc000000096ce79c3fffffffda485d0cffff0c03ffff87c0fffffff900000003fff0fc36931863cfffff00fe4fff80332a080369210400
  | 0, 4 => 0xffff3ccda4c7d8cffff0c03ef3f07c0fffffffda4c618f3ffffc03ffffffc0fffc3f0fe4fe18f3fff0c03f931860055cc3004a4c61802abf03fff03181ff
  | 0, 5 => 0xfffc300da4ffff0d573fc3d2931fe0355cc3f04a4c61803fffffff6931f63ffffc30090000000377b0c0369318600fffffffda4c7d8cffffcff36931f63f
  | 0, 6 => 0xfffc300da4c61800000000096ce09c0fffc300da4841000033003d26f181c30003cff00001e0feabff03ff03ff9c355cff0f4a4ffff0e23bc00f66f1f1c0
  | 0, 7 => 0x55cc3004a4c61800000f3fc0000703faaffc0090039e000000000096de8bccaaffc00d9bc6070ffffffff69217c3faaffc0090001e000000f3fc96c0003c
  | 0, 8 => 0xaafc000d80c60002abff0036031f003fffc3f0da4c618f15730c0129318600fffc300fbcfe1f03c3c0c039efe0fc0aafc000fc0c6000377bcff36931f63f
  | 0, 9 => 0xaaffc00d80ffe003ffffffed6ce09c0ddecf03da4fe3f03fff0c03f93186002213cff25b39e7ffffffffe4010820cfffc300fbcfe1f03fff0fc240000000
  | 0, 10 => 0xaafc0fffc0fe00fffff0c03f9318600ffffffffffc7d8cffff0c0369210400fffffffda4c7d8cffffffff6931860000000006fffffffeabf0003f0318000
  | 0, 11 => 0xffffffffffc7d8ffffffc3ff93fffc3ffff3fc9000000015730fc1bfef0df0aaffc00fdbffe703fffffff6921743faaffc00900000003fff0c03692f0dcc
  | 0, 12 => 0xfffffffd80c60002abff003f6fffa00ccab2fcda485d0ffcbc0c039efe07c000000006fffe1f00884300c96ce09c0fffffffda4c7d8cfffffffe4000783f
  | 0, 13 => 0xa03cff14301e0fc0000001bfffffc0ffffffffffffdfcffff0c03ff3f87c0ffffffffffc618f3fffffc36931863caaffc00fc0c60002abff003f6fff9c3
  | 0, 14 => 0xfffc3f0ffffe1ff3d7f0c03af3f87c0fffc3f0fe4c618f0283f3fc7001f83fccabeffda485d0ff76acff36921763ff5f0300e3ff81f02abf0003f03f8000
  | 0, 15 => 0x55003f003f0018f3fffffc3f93ffe3cffffffffffc6180332afbff69217c3fddab3ffda485d8fd5400ffc0900063caaffc00fc0c7c003ffffffe400e79ff
  | 1, 0 => 0xeeffeccda4c7d0cf77bcf336931f6330003c0f00039e70eabff3fff03ff9ff0003c0000039e003fffffff693ffffffffffff9000000f0033000120318000
  | 1, 1 => 0x88ef000d80c7c003ffffc03fffffe00aaff000fc0c7c001573fffd293fffff00000f00000000f3ebf0c03fe3f87c0aa33c0f900000003fffcff3fffff7ff
  | 1, 2 => 0xfffc300ffcfe1f00000f03c96ce79c3fffc3f0fffc618f15730c0129318600f0fc300eb8fe1f015400ffc0900063fccab2fcda485d0ffffffff3f93ffe3f
  | 1, 3 => 0xfffffffda4c61803d7f0c03af3f87c0fffff00da485d0015730fc129210430fffffff90001e003ffffffff93ffe3cffff3ccda4c7d8cd5400ffc0fc0063c
  | 1, 4 => 0xddeffffda4fffffc000c3f00000703fddef3fcda4c7d8cc0000000000e01c0ddef3ccda4c7d8cc140f3fc01c0783f000000f01b00070ffff0fc3fff1863c
  | 1, 5 => 0x2210c3325b382733ffffffe40007803fffffffda4c61803ffffffe4900063cfffffff9240018fc884000096ce01c0fffc300ffffe3f30000000096d08200
  | 1, 6 => 0x5503fff03f39ffff77bffff6931fe3f0003c0f00001e00ffff0c03ffffffc30000000000382733fff0c03f93186002210c3325b382733ffffc03f93ffe00
  | 1, 7 => 0xfffff00fffc7f802a8cf002d6ce780000000ff01b0007fffffff336931f63300000ff0000007ffebc0c03defe07c0f0f0300e7bfa1f015730ffd2ff187ff
  | 1, 8 => 0xddef3ccda4c7d8cd5400fc00fc007fc55cc3f04a4c618c15730fc1bff1863c050fcff08407e0fffffffff69318600000000025b000003c3c0c039efe07c0
  | 1, 9 => 0xaaffc00fc0ffe70eabff003ffffffc0ddef3ccda4c7d8cc000f3fc0000003caaffc0ffc0ffe00f73bcf336931f633aaffc00fdbffe003fff0c03ffff87c0
  | 1, 10 => 0x3cff00001e0fd573fffd2931fe3f00000f00000000f0000000096ce09ccfffffff9000000f15730c01bfff8fcc3354d0325b7a2f0332afb3369217c33
  | 1, 11 => 0xddec300da4c61803ffffc036931860000cfcff480c7e0fd540fffc0fc07ffffafc300ff8fe1f03fffcff3fff1f63ffffffffda485d8ff77bcff36921743f
  | 1, 12 => 0xffff3fcda4c7d8ffffffffe400e79c3ffffff0ffffff8f2a8c000240000000fffffffb5b420803ffffffe46c001c3fffffff9000007fd5730fc129318430
  | 1, 13 => 0x25b39e7ff77bcc036931f60055003ff0000007fc0000001bfffffc3aafc000fc0fe0000000f000000e79c055cc3f04bfc618f15400fc00900063c
  | 1, 14 => 0x203cff04301e0fffffffff6931fe3ffffff00900000000000f03c06ce79c3000000025b7a0f000000000000e79c3ccabecfda485f0cfffffff36931f63f
  | 1, 15 => 0x6fffe1ff3fffffff6831860000000006dbffe70fffffc0369318600ccab2ffda485d0ffffffffff93ffe3f55cc3ff4a4c618ff33bcb336931f433
  | 2, 0 => 0x55cc3ff4a4c61ffffff0c03f93f8600aaffc00fc0fe0003fff0fc3ff3f87fc50cc3004a0c61803fffffff6931860000000ff01b0007fffff0c03f9318600
  | 2, 1 => 0xffffff0da4c618f3fff0fc369210430fffffffd80c600f0895300c96de89c0fdfc300fbcfe1f00000300c000e09c00003cff04301e0fd5730fc1bff1863c
  | 2, 2 => 0xaaffcfffc0c7e0fc0000000900e7800fffffff90001c0fffff0fc3fff1863c550030003f001800000000006c001c355003fc03f0018fc000f3fc10c0f83f
  | 2, 3 => 0x77dcff06e4fe38f3ffffc03fff18600fffc3f0da4c618f0000f3fc0000703355cc3f04a4c618015730fc1b93ffe3c0003cff00301e0fffffffffffff87c0
  | 2, 4 => 0xccab2ccda485f0ff77bcff36931f633aa33cffb5b39e7ff33bcbf36931f43ffffffffda4c618c377bcff369318600aaffc03fc0ffe7015730fc1bfff87fc
  | 2, 5 => 0xc3325b3827315400ffc9fce0fff55cc3ff4bfc61ffffffffffffff87fcaaffcfffc0ffe0fc000f00000007800000000025b39e7fc000000c06c001c0
  | 2, 6 => 0x25b380703ffffffe4000003f0000000000420830000f3fc96ce79fffffc300ffcfe1f02abfc003f03ff00055cc3f04a4c61802a8cf002d6ce79c0
  | 2, 7 => 0xf03cff14701e0fffff0ffffff1863ffaf0300900000000000f3fc96defbff55cc3f00000000f0000f3c0000e783c55cffff4a4c7f8fddf70fc1bff1863c
  | 2, 8 => 0xaa33c00b4039e002a8cf03ed6c00000ffffffffe4c618f3ffffffff03ff800aa30000b5b380703fff0fc36931863c00000ff0000000fffff0c3ffff187c3
  | 2, 9 => 0xaa30000b5b000003ffffffffffffe00fffc3f0fffc618c00000000000e79ffffffffffffffff000000000000001fffffc300fffc61803ffffffffffffe33
  | 2, 10 => 0xffff300fffc7d802abff3c3f03ff83cfffffffffffff8f3ffffffed6c00000ffffffffe4fff803ffffffff93ffc33fffff00ffcffff01573ffc1293ffe3c
  | 2, 11 => 0xaaffc00fdbffe0015400c000fc007c055003fc0240018fffffffffef3f87c0ffffffcffffff8fffffcff3f931f63f000000f00000070ffffffc369217430
  | 2, 12 => 0x3cff00039e7fc000000006c003cc2210c00240382002abff003f6fffbccfffc3f0da48410c3fffffc3fffffffc000000000001e0ffffffc03f93ffe00
  | 2, 13 => 0xfffffffda4c61803fffff33f93ffe33ffffff0fe4fff0c0033f001203ff80000cc0f0480c600f0884000096c00000fffff00fe4fff003ffffc03fffffe00
  | 2, 14 => 0xfffff00da485d003ffffc03f93ffe00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 62 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 62 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 370 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 370 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 370 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 370 then wireAt i else 0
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
  | 4 => 3
  | 5 => 131
  | 6 => 1879
  | 7 => 3362
  | 8 => 796
  | 9 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xcf6185267133b436616d4a3f
  | 5, 0 => 0x8b3ac6fd8af25aa78acc4db58782a3847dfd40227df6b2f777cb72c4776894ea72adbab77149374170f467e770db02016cac61eb6a3a7e966877804a684193b7678474b1674f8d9265abe7b66103126f5f7191ac5d98aac05be8b0d25a00542457c3e94c5700d2e25307949c525a7d0c52032b2851d48fcd4fa0e1a74d0bc2944d0446674af9f0f14aac220345794b394024d9d93f706b013f36dd0638da93613828245b37655d4a36a87d8a338924d03199db27313afc872fee920a2daf3a992a8b227c299d394328645823275576dd25e5656123b9e3781ea800081a2d1dc4118b9893110a23010c6a818e0c3dfa730b9f064b0b3b4f3a07b221b9008b74c9
  | 5, 1 => 0xf6d38746f4e3c551f3e87a05f2ee72eaf26e87b0efdd33fceeae392beb778e0ceb08643aea8972b6e90d807de8890206e7ff909ee3e054e6e1e2ea60e17a495be1439776e05b2b48dae8e35bd99dfb4cd896d77fd84ae693d79e9704d3f0d811d1aab1b3d1454692ced23838cebb2008ce33c334cde837f8cc043fe1cae68af6c73eb706c66d1993c13e126ec02ffe5bc01a880dbf53f71cbc7ec7a3bc56347ebbfec185b8e5792ab840e637afc8ca8da8f18eb3a7fed1d9a4a48c63a22682d7a13c0031a014034d9fdd4e8d9f36a4059daacb649c7da0f89c4412fd9acf7bc599054aa296a7a59996905e2395355a5294a7e8678d460a7b8d43e8bf8b7b8b2f
  | 5, 2 => 0xfeebb3cdfd555b0cfb25b6b8
  | 6, 0 => 0x9ccefea09846ee10975c09909735a13096d5725091e24340902167108f106b808ee2e2e08e2705308c8bd9e0893b4320841c1060802035c07fc2a6107f2884f07ea735107aa438007799559075b3a9106ce7657065bdc61062e88ab061326d7060b121805f6923405b5156005a24b000541590a0524129005006f6404da3bcb04c2ff8404675516043aed2d04323dea03e3ebfc03b92f86035fabd7034978da033b7e39031cac0402ed76e00237f04102299d0602196a260209b5ea01dfd9b001dc1a77015cdcac014a9046013304a1010e5fed0104746d00e3cfa400e1c23f00c2068600be81c60079c6ed00676462004c81e6003ec2fa003e89ff00111535
  | 6, 1 => 0x10c7488a10c1f73d108fb9b3104ecd731044224e102e5936102cdcdf101a96f20ffe6bd30fc6bf800fb28dd10fafdd100f7d9c3f0f6e9fc80f63e40a0f412a820f3da7550f246a970ef3a4f40ef23ce10eb46f800e6bfede0e6ab3730e3f6aef0e0987950de832d80de17a7b0d8b6eb00d8687440d82c7b70d71c7020d6d40f70d65614b0d587b960d346f040d26bcb40d239a210d1acb270d19cac30d0aaccc0d048de70cfce69d0cb103ab0c72443c0c366bb90c2365bd0bf5b6c70be6965e0bd59f9b0b96c5060b760dc10b36cc340af8a12d0aef94b30aeae5e70ad0a97b0aceeb270a7db2f10a4c01230a4971130a3acbeb0a2cfc5c0a0a630b09d61b67
  | 6, 2 => 0x196ca7cb195f86c5194ecc78194387bc1942306d1939390119366cdd1909f3b3190865031903cc2f18e6db0e18a79c251862f0f8185e10ca18306173181baea417eb03f117c3c5d017c28b2c178f4dda1781332d177aacfd174e08f91700e18816e45d3f168f8c4216597d231633234215ff4f9d15fec0ab15e4ff0f15b97a6e157925a2151b38c41507f4a414fc4c3b14cd083e14c3927014bff44f14a4a043149a449b148fb80314807fad14409d7814230f881411bdaa13ddba9313cde84313c88b371399765f136ffcd2136ca9f71302971b12c25b6a12bedf7a12b4ecaf1212da8d121188c01209d77711f932bf11bf54fb116923371121a8c810fbdbdc
  | 6, 3 => 0x2214c42521df45ce21de270c217d3c74216ad1a421270e38210be99720d6292e20c3fe2c20a5a69b207fdde52033bb24201dd60b20171dae200632011feb98a71f977c021f96349e1f6cbdf61f6c39791f6134931f464c141f4309b41f3289d01f2d70931f04320a1ee9e6871ee36c6c1e7bd6e81e5d01b71df611d51d4812ba1d2f3b941d13bce71d0b79381cdb94cd1cad19f11ca3edd51c4d78f11c1e8fa61c16ad4f1bfea5651bd9da401ba8fd461b84a2d31b4f2a7a1b4e10d61b39281c1b318db21b1813861b0cd8ae1aeeecf11ae69e9b1ad3f78d1aadf2291aa646d51a7eb57d1a6491dd1a612f3d1a047ed11a0345c519eecc1f19e7f2bb19c3a55a
  | 6, 4 => 0x2be72ffb2bdf030a2bc8daf42bb3043f2ba8b32c2ba21c452b8ad2742b77d3a02b301c842b2557b72aebba502ad4a7602ad41a8a2ab777d92ab3b9702a9f796c2a936c3b2a68a0fb2a67f8612a2ce50c2a030b1729cccde029a54fe429754268294128d728252da9281aa24227fc1c9727e7337827d4359227c90d42279dd63c272f29512729f37b2722d6b22709e09526d7682126c5dee7269e135326948492267a94e8265504bf26470a1e25db464a255ec736253ac5ae2525b2732517417b24fd9f7c24ef1b4e24d8775024228811241a31e32409a25b238fb1002380a376235cad8f233903302321d5cb231e2c6122de31a722c34837226689bd221cefe4
  | 6, 5 => 0x34bd92e334aa18783497a755346b347d3462e0c6340a096734070e2c33b30bb2339d9090337e40d333784829335cb16b334396ad333be4c73316cea832fc7e7c32b1fb0f32adedcd32a2fe0032998b1f327fdad33277b570325f77133244225b322895b231ec04dc31dbc2ce31c9521331c3429f3159fdbd314d6823313736ce3134e2c2310ec67b310e029330de9b7430b17a1b3084c0f9304ad35c30385dff2fee920a2fd92bf92fcd65f22f622a7e2f2bf40f2f07d3832e6505902e5afc922e574f0b2dfb7b312d73aac12d5589cb2ce9fef52cd675732cbd08902cbba9a62c741f572c5aedbc2c40d04e2c346b1e2c26e88b2c225dae2c1ab5212bedc5d1
  | 6, 6 => 0x3ccc044b3cc8f5ee3cc117773cbb41b73cb1bcf83ca6e70a3c8da8ad3c70fdd33c6b9a2c3c3e7dd23c307b343bed02d33bd988683bcf5d133bcc4b8e3bb8d1233b2934f23b1572ae3af9478f3af2d4123a99d8613a8700d43a7877fb3a2c1a463a096a953a0170b039de760139c62a573984d56f3957eefb39516156392a9df138fabd8738f62c7238ce9dab3897bbf638963f02388b86a7386b5edd3862b37a38591bb53825aceb3813808937ed541f37ce508337bf091a37746e86374712233736543f3710e13e36d44fd936c83d13368022d5366e59d63606505535ebfe2135db5ed135cb85373573be3b355ce181352b673c35111a5e35006e6d34cabb20
  | 6, 7 => 0x43d81d6843cfd02243c9fa6243b44f4d43aebfc6439c6158438fa0f043830b5643545411433f33df42bc40ee428795ab427588b942428edb42371c4f421ebbf1421e5f374215edb14207fba341fbbd4441e4649a41d13dce41c86d4241b7338b41a8910c418f0418415c31d14158dbc34149f338411e0a5d40dad5ed40c7a14c40b46f8240902041407e773e40755f544017051d3fca53903f9a3f523f89443c3f5ad5703f0c18a63ee65c843ee1edc43e968b7a3e83a7693e76ecc63e4f02e13e37afcb3e02463c3dfe7e273de8be233dd6f5be3d95aefa3d7a55bf3d279ffe3d24cca43d2400af3d1ac37e3d13df543d0db6493cecf5b13cecb24a3ce64e8d
  | 6, 8 => 0x4c9d68384c9462f94c78528d4c682f124c0f2eef4c02f4b54be63f9a4be3f7294b8509614b3f38e44b0440de4aefda944ae5bac34ac5524f4aa5a4de4a9868ce4a6799b24a65d8bf4a43e8e94a42da4249e161e449adba254951b42d4924a65c49221c7848e2075648aa71d248a802b348a37b1b4882fbfa4880f2af4842b8b8483fceea482c4a444802432547f55ddc47f11d2047ea2e5c478d720b474b80124747d83d47398a6446f4a78c46c5d71c46909b67466a957d466769b345ec42b745dcd6e645d333c345cbad94458a525e4585a5714584666b457215a24565c175455c0af9453e2f9d450b60cf44a8d58644890e6a448253924479c58e4432f280
  | 6, 9 => 0x5738c89656d7aa75564852af562a24d655b4101f554fc9c0554185cf54f3db2254e3a07254e1991154df80e7546cfecd544c52b45433d000543154da541a98715406794953d6f88b53967ffc536d6fd35362264c534cf484532cafce5311ad6052fadf4b52f8353a52ce335352c8568d525a7d0c524f44a55241929c5220db57521e0c0e51f4736e51e678cd51b088245179b8bd516e8987515be61250fbe2dd50ec057f50d144ef50c4298450a17daa50a07bc150993e4b50875caf4fad7de54f01a77e4ef951b64ef8e7074e8a8cbc4e3ba8694e1c93904df4d6e84d78d8134d76225e4d3adbc34d2fa2224d24b39b4cfc13854cef0d564cdf88944ca84ab5
  | 6, 10 => 0x604d1bf36042c925602dec6e6012eb235fc99f425f97d9535f65918f5f3c4d2a5f2a50a45ee392855edb2f095eade76e5e91fd855e5c155d5e199a5c5e11aa645da3704d5d97b4845d6d27f35d5faf5a5d38dd815d2826095cbd0c445c7b46455c6378a85bda7d1f5bce98eb5ba3ac075b4534845b319a335b1ee78c5b17aa895b1531f45ae322265ac1b57a5a85e4bd5a802ec95a4b1d0d5a28fa3359d3c8f859d19f3559a8b823599f426a5986e798595c4bc159504b47594b2a54591f33c359147de0590ddb7b58ee9eb458a982b858901a315886cc3c5876db0f586c814c5856d8e45813e9de57f9fa3457f4a66057bff59157b7221357af346c575aab96
  | 6, 11 => 0x693515d26908b0bb68f959e36894e25e6841b73f681e181e66ebafff66c8a3a166c1eb4466beb04866b5ab6f6695821966900713665e6a4c65e76d9d65dd576665bfa74d65a0b630655ba4496541df26653c621565217996652082bb650cc6c76474622a64523dd6643475be63f0d0fd63cdffaa63b2ef3863a0fff3639f74cd6371ddc2635e23ba6343f34d6341fca563243b65631b053c63173536630b82e66306d00063045fa462fa6cc462fa5b2662e3072262b5d27c628562b162776656625a42536253cadc61f2392561da81d361c2e11c61623570613e44c4613ac9b16131913e6123c792611a2dbe610c4def60ea01f160e6d9dd60e1613160cae41a
  | 6, 12 => 0x7259ef837249175b7232f81a7222a136722046f4713a15af713996b6711266fa71118451710b4a0670a2d7707072b064704e02c9703fb4ae70334bc2702be28770111c016f74a14a6f530d7e6f4488c46f13940b6f118cec6ec56fd86eb644626e95cbe46e87d4966e68901c6e63675c6e5f2cdc6dfdde856dd75c4c6dcce10f6da43ac46d60f0766d48e0e96d41988f6d3a59d76d306f266cffd2556cf6614d6cf1d7b46cc3a1fc6c6fb2146c524cb66bfe54846bb673cc6b9062d86b8305026b4574c46b12d5f36b07e4386ae8dbaf6ab3a4d26a650a676a57ae7d6a498d116a3644a86a2f9d676a1cc26069ff206b69f8241769d815e769904ec9698fa20f
  | 6, 13 => 0x7ab4d6fd7ab1dbc27ab109807a98c0657a65519b7a4e55687a077f0179eb996e79e5488579db171879cac48379be123479ae20b3798affed79861764798530c5795375ab793159e17924f94378e720cf78e6a2ca78ca47db78a42164786e0059781a9e9d7802a9b377ef892d77e9e91277df3a8e77c774c977b61eef778a1ccb7759b91e773bf66a76ff6e9f76b9c8f676a061df764e9ce37640fcdc75e6a44975d6a32675ce9dfd7583bad2755efc2e74ff006f74ba25657466d32e7465a58074490690741998e573d25aa773a54d8e73a2de6f737dd7b6735f2646733d947472f44bef72ed833572df1e8672d8295372d246b872a41c1b728c488872756d68
  | 6, 14 => 0x849badb084521a4884337d3a8408b73783779142833a394482fbd59e82e309bd82966f398267cea08264d65e82504b4c82027b8d8200577681c6fe7b81aa8f6b81a2da8d816e95218130511e8127919e8116926580d5b09b8096e297807fd65d8070f7ed806f7e4180623a4a805d7eb9804893bf8033b1ee7ff55b757fb9a3837fb7d8ea7fa1636c7f8aa3427f7740147f67f38e7f447c717f2957487ec84cbc7ebe4e1f7e66b4297e3e473a7e32e5ca7e0136aa7dfaa8cf7de84f8a7dceb9d57dc6060b7dbb95af7d8893207d7cf86e7d1aeac87cea13247cbcea427ca36a957c92737d7c1c3a617c0f957d7bfee9b27bc8de107b745e2b7b3424817af8510a
  | 6, 15 => 0x8c810a2e8c7e01598c5d77488c4297358c1ce3388c15097a8c0445a08bb804688bb61f048baa665b8b6a6dc58b403a588b320d008b2493248afce0bc8aeda0ca8a99fb468a858a8c8a40e5fd8a3a6e868a3818f18a2dd8ec8a1f407789ef9d9889e3441c89acca3c8989ed488983b115897219b5895f03f78938c81c88b7c3ca88add6bb88733ad8883ba60a8814901887ee04fe87ea798987e36fd2877fb0988763d5ad8746b330873388a887191cef86c1d2b386bf5bc386a152df8648b93d8635fa94862c75ef8612864585edb738859c1a6f857337a78549eb1a853cdf3b853afc4e851f812b851d5f9c84ecdd9e84de6c4284ddb2d284ca677f84a94bbd
  | 6, 16 => 0x94897b689444d957941b8bbd9404080993f65cc493e5a95993a70e2e939f7b079393cf45938cba049364b96b9350dccd934835ce933d8be793157a529310d17d92ef6b8a92e4347492dfc98a928ec4bf9253800f92479fd89235c3d992334bcf921ce852920de8e991f48bbd91e7d7cf91db2e5091b98c0491af0e74919aa82a9108c8fd9106b74890f11e2790c0e845908d797b907b83449043bf1890411bec9016c5088fe5b8198fcf2de18fbc8f668f5f0c8b8f53d1868f5036c18ebf303e8eb4be308ea57ae08e953daa8e40ac4d8e27f7118e1210f28e0bd8058e031ae38dc55bde8da64af78d6a5bdb8d395de38d2305bf8d1c941c8cf46d2f8c9145f9
  | 6, 17 => 0x9cb899799cb40b2a9c8897909c7c577a9c7981fb9c6ef16f9c422da39c028b339bdf1a989bc7c11c9bb8fe519baf12d19b7b193b9b4c08ad9ae5eef39acf7bc59aae33b29a916f0e9a4562739a42841799eb5c6399daa0b799d62be5999d7d6a9987bccf9956588399334a649912b238990b319d98bdc71f986194e0985dee06985c0cc098535c6f9812863197fc08d997d5717197cd170c97ae15a09796bd019776fc4397434fe697322a4597301c4697257db397140d1996dc4b03967ba943965847ea9649c5cc96350a4a96053d6d9602e23c95b0622e95ac751495a41f4c958dbf9b9579562a9561591d951eee9b94f310a594e675ff94d2b3bb94b1cd8f
  | 6, 18 => 0xa534e91ca51431d7a4cf7ffaa4cd92b5a4c467f2a4b5016fa48c1c24a488077ba46d2b07a4548742a3e58d5ca350e64ea343ffcea315dcb2a30f4518a30ef53aa305c557a303538ba2fe4d6ca2e5b973a2c5fd8da26940f0a25c9050a2500856a21e578aa1e14082a1d06b86a1c2781fa1232981a1203fb3a1060f46a0c72194a07e968ea030101ba0264f79a01dc7f1a01100929fca914d9fbf4b769fa6bf909f62151a9f39625d9f22b8149f22424c9f21a8a59f194c069eda370b9ecac2ef9ebeb7749ea4c7ca9ea28d089e8e2c509e51386c9e28d93d9e05792c9dc78afc9db811019db50ca39d7874d29d43c2f59d13f6189ce633969cc565699cbb2dbf
  | 6, 19 => 0xae26cc26ae05372dadfa0a63adf945a0ad86b866ad8439d5ad6cf9cead625c85ad31cd81ad245454ad0937e2aceb3cf9acc1da37acbfb9f3aca3d123ac9d18c6ac420587ac3fc370ac2d654dabd3209dabcc472cabb884e8ab8765cdab86e44dab83860aab7f0298ab7078e7aaee736eaaebe00daadfb3faaac867d9aac17914aa939139aa65c5fcaa50b8bbaa4e54c1aa3a896aa9b6507ca999fc8ba983feada938f95da8d130caa88deeaea839b50aa831e22ca80fffafa8064a17a8035edba801fc3aa76d8d7ea76c111da7586ab0a7511ee0a6dfc99aa6df1a7ca6a6119ca677ffbba6695dc4a65948dca6084a97a5dc844ea5cd701fa5b38075a567f332
  | 6, 20 => 0xb636f39fb626a68bb61c5cabb5f2478bb5cee40bb5b3c17db5a62596b55efa26b4eec18db4ecba6eb4cab4e8b4458a1bb437a193b3c6d237b3bc54d7b3910a05b33c1df8b3399414b30d8f5cb3096afcb2dd7316b2da08fcb2d875f3b2c7d9f5b2bb0020b2b6bf1cb2b0bf70b2af5908b295a255b22e17e1b22d7a38b22b9b1db219bac1b217d1adb1fdca58b1f2c0d4b1a3411bb178830fb14c8b93b0f45aa7b0da6afdb0b489b1b096beedb08d0a5ab08ce65cb067f91bb05e1bdcb0282001b0251f29afdf8a8cafb317b4af8c9613af665442af4b5a76af4a7957aeffce93aeffc099aeeb3bdcaec02b60aeb5e1d0aead353fae9cb2edae3d05efae311898
  | 6, 21 => 0xbf7743febf3fb513bf3b7c30bf18cdefbecb0a92bec1d04cbe2e3c0dbdf5cc1fbdbc8780bd9e4f1ebd9705d8bd1eded4bd15572dbd01345abc987139bc89e432bc8170bcbc4425a1bc417f9ebc1c8108bc04ac2ebbb9d3d2bb933e9dbb6e9c90bb5ee854bb57d71fbb543a45bb51f8b5bb210a7cbb1e61eebad2a9eebacb5e89bac66d34baba43b0baa5b4eabaa41aeaba96e76bba9552e7ba65f75dba5d2ddfba40d302ba39020eba06664cb9de6eb1b9d47be6b9c1d1fab9bd6603b989ec1cb9876d30b96789eab966479fb940962fb93a53c8b8688b53b829956ab7e972f2b7e923a8b7ceeb71b78c3a0cb76a8c4fb7585304b737f79cb6bbaed8b6b85628
  | 6, 22 => 0xca365a8ac9dbee8ec99e741fc9838ba0c939b27fc8f001d5c8ab83c0c8aa93d3c86c96d2c82b78cec7b6097bc73f9da5c70a0c2fc7084c4fc6f55551c6de7f84c6dcb191c692bde1c64c256fc6220958c6139d37c5c1e25fc5ae3553c59d7a22c55a2d90c53d5fd3c52a669fc4e88afec4d08f9dc4a2856fc49749c6c4968cb5c470d3a1c4334c1ec419a22cc3ca59c7c396c331c373c35dc33d4113c318826fc316f74ec2ec0a6ac2cdacdac2c540a6c2c0fa54c2b886b0c28fbb74c20ee8d5c1e16299c1b47ef9c1969878c1842114c1341edac1295d8ec0d08aa5c080aedfc05fca4bc04356e1c03c8dc7c027f43ac01375c4bfe2ac83bfc07607bf8dd848
  | 6, 23 => 0xd30faba6d2e51502d2dcaca9d2b3fe62d2aa61abd269a77ed2592edbd25533f1d24d043bd2190398d21491bed1df7322d1d9f638d1bb667dd1adce0fd1a72a1fd18aa6e1d172db77d15b5376d0cff9f6d068378fd021eab9d009d18dd009066ecfbde737cf69f642cf679dcccf62f9b3cf5ff1c4cf548207cf4ae56ace401871ce3edb8ace364cb6cdf70f06cdef7705cdb413c9cd9a241fcd9727dccd8cca2bcd442983cd2f9a87cd1fce8bcd1e8b8bccfad581cca3c949cc80ca5ccc669043cc4541aacc36d0b2cc1e053dcc1a6f6bcbf80687cbcdf3fecb7f8c4ccb48b830caf253cfcad2adadcad210afcaa9e6a4caa48a89ca76db32ca6eb93bca3dbb98
  | 6, 24 => 0xdc1b7cf3dc179d24dbdd221adbc9a7afdbc78eb0dbbbbc27db8cefeddb87a296db687e7cdb5ed029db2c04c2db200682daaf4034daa76f44da5b73feda3d7edcda039222d9bb071cd9290488d927bc43d8f8400bd8c7e667d89b7e7ed8819422d87adef8d84e9cc5d8415a78d822cd5ad81ae453d7deb2a1d7d23e62d78a3bf6d75c5b5cd751856ed7505b63d6e9a000d6db1998d6c8c053d6bd451bd68258fed67b5dc3d679fb77d6663933d61beaecd60998b1d5fe9f1cd5e94f2ad5e72228d5a78b3fd5a453e7d58494c7d572e354d54ea531d505aa39d4deb2d0d45ab8ffd44b7dd7d3ddd85ed37e4266d364a8a9d34b5394d32ec631d329cf76d32242ab
  | 6, 25 => 0xe5759085e5430732e4ee874de4e004dee499e4f6e487a6a7e445f0a9e4421d53e44106b2e43a52b5e4258699e4234268e41dae58e3e0a6aee3e054e6e365fb55e3500a6be34ea9a7e3253131e2ad3a4ae2a17a51e25816f6e23f74c0e1c71b9ee1b96798e1b68a94e1b627efe164f719e0fe0538e0caea52e0c9bfc7e0addab3e01b5ffee00e3ddbe006a95ddffdb7a2dfe9b6fcdfd0e1addfcfc752dfc76f2adfab15dedf9b6b3cdf9a210ddf4e9557df4719ecdf299cfedf0fd32cdee75804de9c6481de3f0461de2da9baddee1d7cdde9d243dd8503c9dd6575dcdd580b4fdd32340fdcf8a614dcdf3daedcc74f21dc819bffdc7c70b8dc735ecbdc6779cf
  | 6, 26 => 0xed0f0e34ecfc661decd6cd8dec96f516ec93bd4cec532d3dec448b46ec3d6977ec12c0c8ec0abeadebfc0884ebf14246ebe74499ebbc265aeb9e1ad9eb817ccfeb30f538eace4efdeabfefa5eab31610ea9f9574ea8953b8ea72c138ea34db18e9f23870e9d25fe3e98eb7b0e9626b84e95bf40de945c1bce9242fe1e9153832e8fad5ece85d7ea4e8341b1be829fa8be7fa196ee7d9a2fde7cf51ffe7c35f42e79823c5e790f222e771ef2ae7476866e7414310e730e95ee707d935e6fe5703e6e9c1cfe6cae839e6c4793fe6b9cd53e6b1ae3ce698f1d5e68a060ee6815d40e665979ce64acca4e64770a6e62ba7dde5d537f9e59a4bdce5967bfde58ab4d8
  | 6, 27 => 0xf52acd2df524d58ef5248f7df522fa4ff4a13ca8f49b58e2f487a91cf47e675cf3ef0acbf3ea2c49f3d68929f39f081ef397e1c4f3960de9f38ea47bf3803ce8f3787091f3756ca3f367728ef33d865af3039c86f2fffaf1f2bb1180f2a49898f27dee33f2781669f25e7aa3f231b1e3f21bd79ff2199926f20549faf1f32301f1eb5897f1e0b911f1994104f1838c53f17d56c5f1679edaf13e6dd9f100f11bf0e06b05f041fe71f032e88cefcb6b59efc293c5efbdf246efb715b0efab6b19ef48a05bef3f6504ef346df2ef162893ef09bd93eeb213ebee691c30edf86331ede70a39ede166c7edd42bbfeda7aa80ed86f8eaed72f4f1ed24a06aed2150fa
  | 6, 28 => 0xfd1b2b24fd06e326fc8dbf7cfc5e1ae3fc2bba95fc2681fdfc2566b0fc11c982fb917841fb80460dfb50e411fb3b3221fb267038fb147786fb0d44f9fafa525cfaeb53c2fac35053fab6bab9fa861961fa3bd79bf965cdb6f96121d3f9406a8ef92f800df906c042f901dbacf8e88ac4f8de76a6f8bc48c8f8a7f9aff874a32ff8614b10f84d177af82b1c90f8196747f7f85fb9f7cc1af3f7c3e1a7f7c00af8f79ea505f7499f22f737d7f0f7340bb8f72ccc55f70eeda0f70c4724f6dc6607f6d2ed97f6cf8829f6b56e9ef69881caf66ff5e8f655f904f63763a9f60c6ffef60853d0f5f0455cf5e2db17f5c248edf5ba9f1bf572ac08f55cc843f54f6238
  | 6, 29 => 0xffeb63c5ffb73292ff76681bff4d23b6ff320950ff2b8d81ff143597ff0fcbb8ff0becb1fedfea9bfeade0e8fe93f13efe762efdfe5857cdfe2a6f21fe1559e5fdf4a2a0fdd85165fdbfb228fd7b9393fd5d60adfd59113efd57a4b6
  | 7, 0 => 0x44c0e4d044918ea043aed2d043137f104297839040ee78f03e5350003b7c90f03b5ab9d03b50592035e7d080336fad60336944e0331cac603244ef2031ec07e02d33fd402cdd66e02b6aa53028e0d26028cb8b4026b43b2024c795c0248d91c023de49502253f14020a349502042d4101f9a20601e7038d01d8f7e501d5abe601cec49201cd4b6401c8ad2701be086c01bb2cb601b6670001adaa4d01ad3215019f51af019520ef017ed56f0154eef401417d71013f60c6013aa67701349b5c01271ba701185c610118105d00f4ccb100e7982100d67cf900bd3fb500b3627700af072100a0b27c009d0aa70095b9cd0061fd130040ca2f003b0509003a91c2
  | 7, 1 => 0x918ed4008cda1a408c04d1d08ac8c4208aa557f089c4a3d08826e6c0835910108028ac807f8a01807e4a9c907e2a02207b1cbb107a0920907a006f2076b26c60766c93f07417936073f35800733969f073325e00726c6a906da0c8306d1977a06c6272f06a947f1068d4b130682030e067e92390672c3e806487f4b0644efc80626d8910620bd3c0618503a05e596b505d2cb9505cd84f705bf9f1b05b2eac505ab6a7705aa690905a5dd66057fe0da0573298d056ee26d056af0ba0564b381055b94ea0558271f0552f1090548438f0532d237052c6333051d3bd60514ad1204fa6d9d04da3bcb04d6d60e0499b2c104943b9c047d607104715e16044d7671
  | 7, 2 => 0xdaeef0b0d8687440d6773300d65614b0d5babb30d59cce10d41ec050d3448ba0d2f75e70d235c840d16ec7b0cc42d5e0c932bb30c8e99850c86f98b0c7d955a0c340a840c3025590c2dd1330c2d1daa0c25eeff0c20d2270c18bdf80c10da480c0e91db0c0600430bcd61570bb6ced80bac83940ba9e6860b99db650b8e7acd0b898b460b77af070b7770420b760dc10b49210b0b2284d00b0d46330b0807b00af495bb0adb1bc30accc1990abdb8bb0abd54ce0a61674a0a3f15330a3643350a33079d09f5ae2b09a00fc0099cb74d099a7b44098ff9d7098a34cd097f4255097899e80958e6e8095799bd094b711c0941105009280bb209268053091e2434
  | 7, 3 => 0x12d2c67b12c2494212b8dee812a3ba58128ede29128e2fcb1288b04612878f39128628ed1274662d12598b661246e7a71213e2541206bfa51200790011e476b411c7260f11ac0b4e11aa668b1194d57e1182c6e911566e1211514c771149d8ca11418fe4113fcc38112353b81121a8c8111f58f5110608e310d730f7109aa943108dfb00107fb85f10494ce7103d252010391595102603a0101cf310101c849a0fcf05c80fb89c5c0fa498ed0fa21c940fa1b6220f86cbb10f5e8c8c0f4449ac0ee1e3010ed51c0e0ebd9f7e0ea73b9b0e73d9ef0e61175a0e56b56b0e5684bd0e49c99d0e42304c0e41de8b0dfa82c30de050250dd3027b0db766cd0db6ae63
  | 7, 4 => 0x17bee38a17be0f8e17bd685317bc20f017a485a017919cb617803e9d176707ad1747ce401737fa65172babbb171e0abb16fe192d16e4f06916e4b30816c7550716c4ecbb16bca63a16a0d74d168319a41682538b167ebc1d167d58731650371a1645b4e016272e14161a0e2c15f8679715e3d4b915c291f715befc2915b7d54b1599514b15653d6815522f701548cb761538304f1510ba771502270914d57a2914ce15b214c1c47914b1d7e81488aad6148065f6147387c81460a6581454aa951441040d14352eb41425a5261419704e1411bdaa140984d713fda56313c54b9e13ad7a42139b6a84138f94061384bbea13535a81133bd655130de11f12dc1a02
  | 7, 5 => 0x1cb356241c5ed04d1c3dc4361c322ba51c313daa1c0377111bdb51af1bd392571ba8fd461b8c167c1b7d2d141b77905d1b6d3fbb1b5236211b47721f1b350e5d1b31df7a1b1813861b01564c1af0de741ac7fe1e1ac1d9641ab708871aa0a2381a9a638c1a8dde0a1a7a03901a5d2a9c1a370f6f1a2448241a23412a1a2016841a0fd8341a0a201f1a08755d1a03d06319f656af19f1274919dc4f5a19d3606619caaaa319bfab7f198dc9d61957081119362739191c880718f5ed8f18e7236d18917f94186b8f5c18691d971867f91c1866712a184e84e31843d43e1826d6a6182077a4181b6ec81814c18e1806210c17e72fef17e17fa417e0543f17c0c8c9
  | 7, 6 => 0x20ea5c4720d83d9920c4fae520c1d9bd20b6d82820a99be12085e0ed205e6b15205b2f7d202d9691202b40b2201dd60b20171dae200bd4761feab4831fce16b31fc587ca1fb2e6a61fa76a351f8d8b901f72fc451f609dec1f5033921f464c141f3e23d61f3d2af11f3289d01f2f304f1ef397781ecad99b1ec8714f1eb906901eb0d6b31ea6c9741e9a33da1e85d81f1e6e6ef41e5db8e11e4f8fcf1e28bc161e0c97d61df5c4f81df400891df3a9141ddcb1aa1dc7c5df1dbf2e791db48e521daf8ff81daa88951da33ebf1d859dc01d844cf21d7ea25b1d64beba1d3526381d2535041d1de2b21d1a31a91d134ea11cf9bf5a1cf95bda1cc7102c1cb89895
  | 7, 7 => 0x257d279f25720095256c718c25651281255e76eb2543e48c2534ac36252afef925271dcb250869ae24f7543824ecb71b24d0b13d24c9c37e24a4de902494566b24879a1a246a582c245dbecd243947822422aaa32413c82a2408780523fa7d6423f8458923efb98523a580602399309c23949ba323941853237f82ec237b121b237396c42372b9f2232fdfb72329b2132305e8be2304dae022feb35822f2103122eebb1f22b12ef0229c1ee7229ba06f228611c72279c58122340de7222e28232212a5e521f8747b21da3c202199873d21914e6a21734a8821677a512161cccc213cb7fb213b829921356e13212bd5322118d8ca2111528b2104da7b20fb4f13
  | 7, 8 => 0x2b6a75fb2b6692a32b411ce62b2f03cf2b08aee72ae9f80c2ae3339f2aa75ad22aa3544e2a735c5e2a71ab6e2a71985b2a3e986229df172029bfe79b29b9ad6e29a1d06029944df7297400f82961114a295682c6292d555f291b3f0628e07b2128d4763b28c54331289b7f93289b6973289ae8a12898a3ce287632fc287085772868c6752866bf56282ec36b281e7a94281aa242280ef3e627f3768b27bf8f032756edd52748f334273c4f3c2737a5c426fba0d926f8d6fa26eaa65f26bbad5026b622e026b3fac62658bbef26541c3f26451af0262d00e7261b69622618d46625e0c43c25c7bf3b25c7b42e25c57f8825c5372925a77f2025a5a005258bc160
  | 7, 9 => 0x2f56ff032f3d7c162f2f81752f2d333f2f14219e2ef03b572ee9e7722ee6a1a12ed8ed3c2ed3da532ec9d2842eb036902e956ce12e8202322e802b212e69e7812e5967922e5958c42e57a0d32e4563712e3448982e1f778a2e11824d2e0f57cf2dfd8d012dd67aef2dca71d42dca65fb2dc41def2dbad7ea2db8ca292d998e6f2d6ecb4f2d48cd4d2d45d8fa2d3c059b2d3b0a4a2d2ab13a2d1975e12d0b08af2cf712082cf45da32ced149b2cc710002cb458b02caf149f2caa7b6b2ca863242c9474892c35d6762c313b222c06c5122bef46752bed54a52bd7f9582babaa682ba8dec92b93415e2b8962062b85f8632b84ea3c2b77d3a02b763e862b6d142c
  | 7, 10 => 0x34d92a7f34c730bd34bdcee434b3dda734a3b43e34a16be03497f91d348ccb0b34824e4b3434cfff3423c6ac3416c90333f8bf9833876e7e335cb16b33513a6033473dcf3344a17a333fecef331102a833102a5c32f614c332b65f2932b5811832afe487329c747a32792ea63276ea7c323bd5343217679231fd8e6531f3ad7631c832dd31c427d731c3c3e1316fd107316e3c87316210a2315708a1314763493146060b3119065430ff90ea30e9ee6430e8222930c0ac5130aefd9e30ae889130a69a1b30a2bdc8309c69e33092718e306461c7304e4479302a880b300278bb2fff0a342ff39f242fbad4be2fb4080e2fa75c792f9ebac62f956b1a2f867018
  | 7, 11 => 0x39111793390d0b5438f9f1d038de45a838cd6f39389ce3993899aedb3898d3af388f3063387cf5323872f20838727b7f386105133827c71137f723b837f6dad437eb4e1037d110cf37cf64fc37cf236537a9c13b378c49d0378b94aa377ae475376cca45375cfd243741770137410a95372aed56371be0213710c8193709314836f43bde36b4db0436a0ff78369528c3368893b63660717436496b5d363f458e363c2f18362ed30d3629f56a362882353622fc1e360d776e35db239335d7765e35c4726635bab5a635b913e835afbee435ac22d83597574d3572de9c3570fd183564cd08355cf2863545db6c3539f0ef3532e67c350e8d4335017f84350161a0
  | 7, 12 => 0x3e7571663e69e9703e698d4a3e52a27f3e3948983e2a98cc3dfe7e273df0e01a3da79b853da7398c3da55a963d967a183d71fd593d4be1123d45bb973d38ae153d1bc8603d10b9f73cf4fcd73ceb58953cc1064c3cb7623b3c7bdb083c79cdcc3c43a1fe3c3d1c933c0f738a3c0c48d03bf8f7873bb498143bb3e9403ba57db63b9fe6d93b9777a23b7827f33b6fd6b23b4bdcf53b2581ae3b22fa393b2279ff3b1ca3af3b1437703af999573ad5b8b23acd06703ac91be63ac39a043aaffb383a9cdd1a3a7a6f103a75749a3a6ccc973a48df3c3a1fbb533a1efbbf3a1a85c339c62a5739ae918a39ad638a398b1c6a3977cb6c395f96ae3946c7173944644b
  | 7, 13 => 0x43c8224a43a70ae5438fa0f043830b56436627984333308f432588e84313a39c430bf77c42f9159c42f2ba7842c961c142bc9c69428916d4425f538b4258c7cf424c63d0424b72b2423d3c4e423aaae6423413594222f01b4203092541f4fcb941dfcc2541dcf2c141be98b941bbd4fa4183d8244178f042416944c641592d8b4149d3b3413d7bb740e6327b40d4c1ec40bd4a3540bc616840a1669c409f63a54099c03b4087a18d407d3646407c91e140658996405326bf4035288d3fd9664c3fd8ec833fc6f07c3fac07783f9217ce3f8b767a3f8b2cfe3f2e71ea3f124f653efbbcfe3ef2c9303ef14cd93ee078eb3ed51f1c3ec683df3e8c184a3e86d7a8
  | 7, 14 => 0x4883147e4860daab485e935b4859eb604828eedb4819f8ac4811e45c47ffbc8a47f9e50047f6dbed47ef4efc47dc3ca447c2ddf347c297004798a98247899ae04778a60f47610a6f474faf68472f84f7472d1a594715d3f9471241884702e8f446f8474e46ec16d446e5d29f46da15bd46c5dd0646bf15114686f23846517aa84646852c462101e5461bc70445de9edc45d63c9845d333c3459706d3459633a2458efd944559b20f4559780a4557a95545516817454206b5452aa6e044fc485744fb38f744c588de4489826f447f5f9c4479c58e44637b7c445bc38044479f6a442c5ec644290d3c4421a80f4407c96a43ff470e43fe0bf143f8662a43ee5e99
  | 7, 15 => 0x4d5415874d5315364d2efb144d20604a4d1a63024d194e6b4cf4ad714ced57874cd4e6414cbead554cb59cef4cb0bb964c70e47e4c4462774c3becf84c19b0034c18d7b74c0c8dca4c034b734bfbeabe4bf51ad84bddeb9a4bbb1d644b9cd2424b9c124d4b81ff2c4b72af304b6ac4ff4b5b0e5c4b5a26174b45bfcc4b4480574b3395384b3060ba4b2460544b0cff514b0c1f604b0440de4afec9fb4afc9a304aee95694adc05874aa74b354a97a0934a87e21e4a07ce474a058ddf49f1948249e592db49cb5ef449c53bb149c137dd49a8de0149a0cb714997ec9a4978a404496f2afd496bf772491e3ca348ff7c7448ee84d048ebab6c48c9048248b2d4b0
  | 7, 16 => 0x521d7b56521c2316520b52db52084b2c51f6b33551d54e5151a88ed951a68b4551818b8851682264514ab3ee5127dd3450e9e2c950cc2ead50af841c50a9c1ee5092b15450897608507568795073a0255072fcc4505cd6a65047705c502cc6e84fb750c94f8a3cb44f7dd0d74f7c86694f5a6fd74f59dde94f3d917f4f3760584f36880c4f25ad804f1368704f01a77e4eddb1d14ed052bc4ebdb7684eabf50f4ea2fe414e9faf814e9ec2704e7421054e68e09d4e5c99474e5a8cf94e57dd804e54bcf84e393e2c4e2ff7f04e25b37f4e10be834e0a2cdf4df6d1214df6470a4dde51224dcc32744d9a7b164d8180284d6517fc4d63cb494d6207e44d5a0a50
  | 7, 17 => 0x56e55a4156e1366556d3c25556cd3b8556cabbf056ac910056461903563e7ee75638135156337c8456261d7e56246206560a056355fdc57d55f8209255e3586255ca845455b239a655b109a555adcb8f559b40db5597600d5593c9de5593c31055784b9c55627fea555672e1553eb09b553a77455539a68b5529dc49550d954954ed09cd54e78c6954daeb1f548cc5b55478803b547827d05431b23f541c7a2054148b1a5405114653f6003c53e05ed253d320e05390ad1953857156535def0f5359b3fb53531b2253302d93532862f053272c7c530f7a3a52f219fd52e9b53252c3536952b8d9aa52b64cc852a402e852996d67528cf084524b30b652253c0c
  | 7, 18 => 0x5a9cf1fb5a96d7c95a8e64465a785beb5a75721d5a61379f5a5f46385a3cffa55a2b544f5a24f22f5a208e0a5a06035559fe281759fe0b3c59f31a5b59e7577459d8d2e559a435c55977c606595c2f3c595af48459213d7c58fc5c9c58f9f4ac58eb35c558c7437a58c59bcf58a7c81058a549a958a0143c589f9f435890443358871ddb588647da58832e415842a1d2583e95a958304ff0581536f85814ae2d5813e9de580558f457f89b7457bff591579bcc90578e7901578e0023578a7e975789f01b578258d0576f0ed7575aab965750f65a574a3c0757321eb55731eb8a5724e19e57241fc0571a96485718f8f75713d6e95711b47356fc166256f51c36
  | 7, 19 => 0x5f43a0ce5f165cf25f0fe0325f0f6f2c5f0b51575f084a655ed0c0195ebfc50c5ebaaa545eb0a15f5e94171b5e6d15f35e66f0635e4e7aea5e422c905e2b0c335e1eb9435e199a5c5e1717b35dfc82eb5dbabd995db7a25f5db46fad5da0cdef5d8cf9d55d7ee7f45d7bfee25d6f4c635d42352f5d3d8c4d5d2de73a5d2c7f165d10e5535d0c7e285d017f515ccb40665cc5a5c95cc01deb5cbfce295c90af7e5c8704475c7c04cf5c73eb605c4539315c3a62465c2b88eb5c27864b5c0413135bd3319f5bd0ba145bc170ea5bb9c0fe5babf8935b96d7675b7034a45b6d297d5b5840ee5b56f5935b53dfd65b26af105aef23a75ab8a9c85aad009a5aa18cce
  | 7, 20 => 0x645625fe6455f22164499c76643c9fe56438e6636438425e63fd846063d45e7463a35124636ea7066361de3f6360cb426347ee9563303bd6632a33a463099de362d4eeda62d4ecdc62d0210062bc404f62bc2e5c62ae72da62adb27b62a89ff7626b7b61623567bb61e3211861c7627361c37cf261a5907461940734616dfee3616d5c2c616ca6fa6168968c6160a756615159d76142791d6116bd4960fd5a8260d6c19560d297d4609540dd608f820d60867eb1607f7759606398dc605f5b23603fd012602ff627602cee786021fb86601ec3da601407685fcd68955fcd32255fbe902e5fae7b465fae57ee5fae4bc85faa9ff55f7741105f6459b65f4dc09b
  | 7, 21 => 0x6a03c48169fccf4469f45ddb69df3e4269cd1f9469cae70769bc6b26699d967b69904ec9698f8f776982d36769627b626946ec7d6930df5d68e6746468c733d268badc8d68ad94f7689eda76688509b6686279fb6845e9646822486e681a9d2368155dca680b95b36802b2e767b9639767990ce0676ca7536767de4a675290e66742a7d3672e59816722c013670641d766f4d3a066af526f667d23046678e449667312616671fa7166704cbc666d46b4661f526266113c766603f64965f7ea3565ca57fa65b9e4e5658fd573658297b7657bce9e657665f0655c4e5a6505d9b164cec4fa64b7656c649f79ed649434126482b4d964762c7b645d572a64581fd0
  | 7, 22 => 0x6f9d96116f9d17036f93c2616f90acd36f61c3f26f2eb18f6ef5715c6eec8df16ee55b736ecf3bf56ebfcb176eacfb596e9e44216e8e3d2d6e7696f56e73d1506e21547c6e09f0ed6e06d3386df1abd96de2735a6d955f766d939a626d8340c86d8278a86d72199c6d60d6bf6d00a8586cee2f236cdc10756ccddb9f6c6b07056c5e9d666c2048726bd0be576bbbf1be6bb6c94b6bb337446ba70ca76ba21ac26b9b9cb66b80cd876b6f4ef26b66d87b6b4774866b3555d86b351b416b298e046b21f2666afd64966ae415186ad768f36accd4e26ac4e77d6aaaf4d46aa0a81b6a7438dc6a4cc3046a498d116a38ec4f6a2f9d676a29d57f6a0822086a04aed2
  | 7, 23 => 0x74a08c63749b279f7480d247747d87ae74552c7c7446e123742d675f7427dc587412504373e4b94e73c4e75773a86ee773a76150739f2b39738b1b16736b23c97350c393732b86d6732864177317046472f3684672c7289e72ba3b1172b8d75e72af2e7d727e079d727d8857726e3fc27259ef83723416fc7211011571fe46de71faf0d171f2bb8171ee71f171ebea7c71d3a02871bdbdbd71894c30717b509b7160043b7152b6dd714ed6f0714e24247145a37d713cd90c7113677d70f7219170e3dc6970e0d1a870ddc82b70d5287a70cf873f70be6121709dfa40707653cd705526b07032d0ab70197dc36ff08cd76fc2e55f6fc2e2136fb60c1d6faacf4f
  | 7, 24 => 0x7926ee99791636dd790082a578f708f978ebe05e78e4682f789e7b0c789456f07883d781786dfc59786b96e1786b20207860e639785d8f9b785978f07856ad97784f94fa784d1d88784166e8783f9206782d5275780cde3877f91bf477ef8a5377e5c57477dcf0d577c666a777af7d4477946c7177852fa27772dcd177654886775c214177496a0977478b117736c8b4772fb0857728366e771e700576f5d15776d0c1e376b5f920769bd9d37693552d768d3e1e76883f0f767020b67655fd2f764ee39e7608c2a775d6a32675cf721275b99bd57594b508758c81967583bad27579e84875619d9a755f44847559de9874e27ce574d3fb3174ad098974a4fd86
  | 7, 25 => 0x7e04ecbd7df7b7d97debd82b7de725347de629e77dded1907ddb6c327ddaf2c17dc84efb7dc6060b7dc1594a7db3fede7d965ce87d87da7a7d5e01fc7d5825417d1857127cf70da37cf438f37ce9659c7cc18ec97ca36db37ca027e27c9b3a417c98749c7c9655797c85f1297c8289ae7c73695f7c2d498b7c164f257c0db91a7c0522ec7c03addc7bc7027c7bac4d1a7ba9e04a7ba6e0cb7b6f6fc87b4e81d47b4b2ef97b4057a57b3dbdea7b2108ee7b07922d7b054cc37adbcb397abb7e1e7aade3e47a8570c37a6bf5b27a5716df7a555d687a39e0987a39dcac7a2269da79fc07f679f1f68579ef6f1079e6d0c779d5e14979c81d307998894b7952a44e
  | 7, 26 => 0x8394a9d4839142598382220a8356d84e8353cd27833e3f8283354db1832a835982f7f5b382f327a382e7ea2982d5c75182a62e8182a5bdea828b485b825d3a7f823c15fd8236f38f8232e6648200c01581ca42a28168cc8a81359b0481342b6c8130b34b812d517a81220cbe80fcaa618094d00f8084d4d28077f71980576af380557b4e8050a21c803070bd80231ba0800f3b507f93f1847f89bf0c7f7cb5047f773bc27f6a46c97f5931ff7f50f98b7f4d070a7f4b1ebb7f348d087f21f4997f1dbf9e7f1a8fd67ee3046d7edf668a7ea9206f7e975b557e8b88d57e770c937e6e11447e6c32297e6bc8717e5e935e7e5268327e49c0ca7e3c85097e151cff
  | 7, 27 => 0x8869664f8867da3f8833f5518826a034881699d18814125c880e5c5387dd26fb87c81a8887baf9a787b82043879dad88878389bf8778745f876dd23687567512874a584a87499d30873a4a428738119c8710d37686dc2aa186dafd7686d5e9f386cbc1ca869e7bad868a74a68682ca8686816a0e864345b386120c3485fefde185eb09f385cccd5385c3ca7585b93e608589ebd2857aead48574e552857337a78564d4d4855e7b9c85232668851d36ca84f321d284eb872d84e7f2f784d765d284cdc56e84c07d1f84bf76a6849badb0846da7f184582d55844e154784493c95843e65c48438c4bd8428a1a9841531ea83c05fee83b647ca83a64b1983a20274
  | 7, 28 => 0x8c86d0e28c83f89b8c839dfd8c7d0a998c7970348c294a908c23438f8c1ee6088c1a6ae38c010d138bf5798d8bf16b828be93fc38bdc7e198bd6858c8bbb021e8bb9cc5e8bb5fa108baeeecc8baa665b8b99d0bb8b74d89a8b6e36028b66e6008b5cebb78b55b5f88b4ed5188b33bd8c8b04dcb88b0267588af2be0a8adf88748addff2e8ac80de18ab862ad8aae30e98a83e95e8a75f97c8a6285d28a252c608a1c0b6589fb74e689f158f189e47ffc89db7b5689d9397389c21aea89bbbd2689b4e72c895f03f7895dfe56895789e78937b19989148cd388d8d25188cb8f6e88c3770b88bd653f88b6d63c88b5d37e88a5b03788899d1c886e1850886d225b
  | 7, 29 => 0x91c994b791b813ea91b629f491a6961191a30ed091869cbe9172167c917016bd915985fb9134859e91248d7d911fadd9910a752e90cd29dd9098b994908d554b90857e20906c05739050defa90304c02902ab44c901df2bd901c386b900b16fe8fd08c178fc3b0598fc281498f7bf8f38f69047f8f5934768f295bc48f14083e8f1133548f0963bd8f05d7b28f042eb78ee69aae8ed6728c8ec815be8e9b012b8e9288ef8e902fad8e7c98558e5910f58e46ca478e3d634f8e29d7d78e1ccec98e032ec18db99b488da2fc958d9e3fad8d9225708d8425078d82a1278d7869e68d6272488d3bd3218d246b6d8d0437758ce6acb38ccda0508cba699f8cb5433f
  | 7, 30 => 0x9677bd2a967748319669a6099658989d96517699964ecda795fb950995dcc38f95c62ad995ab0d5f95a37f2f959ee8589575de8b95522fc3954c1bfa9549664b9509d2c395016fc594d6643a94b8dcd494b701b294b4fa7594a6be2694945a099493f2d89492ddb29489032f948722919485ee7f9477e8569451aaaf942c4dbe9412f02093ffe5d593fca1ae93dc1d7d93da0a2093c41c0193b97ea493aeba6093a98caf93a75ff693593a8c9350dccd9350940a934ff48a931f01e79310398692fb6e8992f43bb592e53e3792b9b2dd9289c57a928215f69281b4d3927e36f29270e19092646ea3923924e7922628d2921f8ff991f4dd8591ecb7d991d7069f
  | 7, 31 => 0x9af215bd9aeb68939ae8c2cb9ae110bf9ad9e68b9acf7e1f9ab8455a9aa3f8639a8eb4af9a850e289a67f3379a64ab479a5e94d79a5e5fd59a4815a89a399e549a2a447c9a22a75d9a201cbc99de6faa99c5d28899bd480b99bb987e99ba47d099ba43d299aed7139972845b99709f4d996bf053995d02aa993b856d9937be1a991be7ad990e95b298f920d698f5fe4c98ceb7f098c6cc9598b7a53898b790f998ac91c3989a6e7d98521b0e9851bf229836ef26980954bf97fd6b5a97d58bf597d2aaca97cd170c97b8aff497a6b384979436cb977abe1e977aa07e976c8913975cb90a974a5a39970c9b3696fce5c696cdfcbd96c9c84396c5104b96889e32
  | 7, 32 => 0x9f444fe89f42dfdc9f31eb719f2309dc9f14d9419f0c24059efc6afe9edc811a9edb144d9ed611319e99c5e79e99574a9e7b41be9e7accc59e672afb9e60f45a9e5944149e5912e49e469a269e42fc499e2dbe589dfbc3f09ded70949ddcb9209da09c3f9d7ab9039d6148b79d5a891c9d4e037f9d4057b29d26726b9ce83a339cbb2dbf9caed7489c8624179c804a4a9c8009d79c67c4039c6775f19c6105649c5d72f29c5935c29c44bee19c27b13a9c14133a9c13384c9c0945a09bd8f2ff9bd4a9df9bd293199bbed0c59bb84b249bab3d6d9ba312b49b9d0d329b94a72a9b9190b49b5bb1f19b53791e9b483a239b3b93bf9b122a809b0590289b0132a1
  | 7, 33 => 0xa304b735a2b12677a2a33e7ca29dcb3ca29b1d33a294878ea28a69a4a2822014a2785d63a26fa34ca26f432ea25d3cd5a241a4fda240ba31a23dba89a2328996a21667e8a1fead6ca1e7ef97a1de21f0a1cc0342a1bfbbbfa1bcf586a1b60c82a180d633a17f2cf5a17dddd8a1677523a14856ffa14571e8a138fd27a1165d18a101dc92a0d176f5a0cfbfc5a0ca5129a0b0d0eba093d74aa07c696ba072054ba06bbb55a06a0ba9a067e650a057b4f4a0443345a0401eb3a03a73baa0279c93a022680ca00f51e5a00d221ba0037b9c9ffa74339fee243f9fde8e619fdd709b9fbed9729fa3366c9f9fff0e9f7a2af59f67cab99f5bab619f52f3889f445125
  | 7, 34 => 0xa76b4f4da74fa659a747d47ca7352dc1a72b3a68a715035ca7147ac5a70c7473a6ea9da8a6c7a8e9a6b680a6a6839a74a6768364a672bf8ba66aaf8fa65cb2a4a6484f7fa62bfff7a61d02e8a5f26df7a5f1ecc4a5e1f8a2a5d51e3aa5c3c151a5bb3f95a5ae4bb6a59d7b87a5912c5fa5815c56a57950e7a56907d9a54fb864a54714f0a54674b0a53f8738a530e5c9a4f94880a4dc8478a4aa894da48a115da47370f3a4733e34a46f45c9a4626ff5a4484375a434ba03a4234630a3f6f2dea3ccdc36a3cad302a3bd8ff3a3b74bbea3a3d1d9a3a23827a390c585a36f580da35dcf08a351f16ca3476adaa3373126a3285326a317fe4ba3091c40a307ac98
  | 7, 35 => 0xad02f475acf4fbe3acf1860bace3d6e5acb391a9ac9fe50aac9f7011ac6a27a0ac565cefac1043eaabf783c4abdc53d4abd61055abd3209dab803d66ab7b4d7eab48556baaee736eaacb382daab8de38aaaa4cddaa939139aa90d43daa6547cdaa43de29aa334d52aa229dbaa9fd964ba9c2e99ca9af98eba9979d70a98a32b7a987160ea9781c6aa9683de2a9536d8da94ed732a94c7334a9375109a929c3cca8ff6b76a8f1644ba8ea807ea8e171a6a894d850a8909481a88c9683a87e9be2a8729471a862bd1da8614cc7a8612d33a85e41a0a85d16b1a8417f09a7e03bcaa7de7870a7db6d6fa7ca4bdba7c839a2a7c5f070a78ed38da78974f5a778c454
  | 7, 36 => 0xb12c4fe4b1295a81b11f0672b118dd33b104e2a9b0f45aa7b0df3a84b0c57697b0c4a235b0a65fc3b09ed18cb08e7f29b088f6d4b08687b5b06180fcb061798eb03b1c5fb011ba9bafedb434afe2ceb3afdfdc54afbb58dbafb5dacfaf6cfa4baf5effaaaf5eac3aaefea2f8aeeef475aee0f9d4aeba08ffaeb1faadaea45c1eaea402e0ae955f3bae8e3c58ae7a07f8ae603738ae5f1706ae5ec4b7ae52b517ae49084eae43e66cae3a7babae29e95dae273e52ae0df060adf473f8adf126b1adcd7a96adc06783adbb5be8adb1d04aadb10f6dadaaf930adaa3296ad81abe0ad7986faad7796d4ad74bff1ad444677ad404c73ad1aed5fad13ee5aad09eef0
  | 7, 37 => 0xb6bbff2ab6b0f2bcb6ad8349b66db2f5b66d64e5b66361b7b63fb49fb63e8ff7b62d6df1b60ea061b5fc08cbb5f4ab45b5caca15b5a03ef2b59cf503b58ff299b581834bb578c91ab5784485b54a1540b533f09fb52bb7ccb526af85b524a1f4b51960c5b4fddd0cb486edbeb4603763b45d4cd6b4367bb2b426fbacb413d836b40748eeb403b48eb401a675b3e1ff2eb3e0afddb3c321c3b3c24a54b3aebd22b3910a05b34d89aab34d471eb34cace1b34254f7b341a868b2e37348b2bbd8efb29c2d66b29a7387b28c1e08b27ab3a1b275c1e6b26ce6c1b268adf2b25bf2acb2466a4cb1d56b86b1a60c98b17c750cb178830fb158ad0fb14872c1b12db808
  | 7, 38 => 0xbbecc5edbbe153b0bbccaad0bbc6c2c6bbba0dc6bba3fbb2bba2f3c3bb9316ffbb7c85dabb6e9c90bb68a802bb688f1abb67af18bb5f66ffbae6efd6bae21233bacbe1e1bac02397ba765521ba506113ba4b124dba427f45ba39020eba35e8acba0ea356b9f6f76eb9d35b83b9cec865b9a1b450b95c1f28b954afd2b954389eb944d23eb924d9c5b9238bb6b8db78a7b8b56134b8b4c543b8a25620b8a0635cb88ec8b7b8750d6ab864fe22b85f5b6fb85802fcb8572b6cb826e967b814d973b80431b8b8031352b7f848dcb7e923a8b7d3b0e4b7c88116b79152dcb777de39b749d50ab7401fceb72a0472b714a43db7140429b6d82b93b6d4d8aeb6c4937a
  | 7, 39 => 0xc124aa0ac10c93d2c0f5395cc0de16d9c0c7c07cc0ad703fc0a94172c07672c3c04efcebc03f650bc03c173ec0324461c01c9ef9bfdb0e57bfd73578bfccba17bfb0bb14bf8fc338bf6dea7dbf6161c8bf604482bf2ea517bf1f539ebf14d185befa817ebef99761bef77d6abeec347ebee9f73abedbb027bec4b84bbeb90e1abeb0c754be8696e4be69df7cbe54e56bbe4f6145be4929dbbe3ae4efbe16890ebe047fa0be03954fbdf79f87bdda3d94bdc06684bdbc8780bdb4a5cbbd85e65fbd858c02bd569d44bd3696c7bd32bfa4bcc92f26bcc47073bcbc62cebc9eab44bc90b0a3bc878051bc79815cbc3b9256bc356830bc1d1430bc1ca523bbf993ca
  | 7, 40 => 0xc7482f02c7433378c72fa268c72a1e6ec722d832c707c833c6f2c7afc6c6f96cc69e7be3c68e1c8cc68d83fac689a16ec654fc98c63fb68ec61326afc5d895c7c5c7c6c5c5b84604c5b34d4bc5aeb032c59db6f9c57ee171c54af662c54585aac524134fc4debdb0c4db0f03c4cf2a05c4828b8bc46caf09c45b15b3c4475fabc4194e91c408b5d9c3f04a81c3d28b09c3c1bbe5c3c143e6c3afd2a5c3822ec6c332d223c33155b1c3101f35c2d1607ec2cf6675c2c2898fc273569ec25db730c24e96e1c24e1988c23b429cc22fd643c2290d86c1f0cadec1de7afec1c8d6c0c1a1f633c172c3d7c171ea6ac160a78dc158b17ac157bd32c1489010c129af56
  | 7, 41 => 0xcc5e9a47cc414862cc1e17cecc1411e4cc0a1f19cc0866cecc06253ecbf80a39cbdd9688cbcbe528cbbcf5edcba4339dcb9def68cb914436cb75e89bcb69ce5ecb50d9e6cb5012d4cb4caac0cb1fb996cafea1f5caea07e8cac05273cab42adaca9154bdca76db32ca17292dc9f3d846c9d0be27c9cac9d7c9aa1f49c9a2c349c99485d6c980ba33c93615f1c92efaa9c90b667ac8f98b0cc8f8b2c0c8f2c84cc8f21298c8b0f4d3c89e0ee1c89af86dc895517ac8870988c8815c03c82a76fac8227824c8122111c806908cc7fcf8d3c7fc6e05c7c41445c7a9a766c7a82444c79efc07c7949d59c78c45aec77fa827c771ae64c76ed2b9c759b303c74d25c8
  | 7, 42 => 0xd16db9b8d16ca0bed130e37ad1279ca5d11949b6d10eeb0ed0f409c1d0e8e5bdd0e32412d0b92cb0d09cd622d08ab774d0825a7cd0733a2dd06a875ed068378fd00f6b6cd008a737d00843b7cfea31cccfe48f53cfd785f5cfc51c1acf7c607ecf73c5f6cf5f67fecf548207cf5420d8cf4e52a2cf3e09cbcf2cecafcf12a7d5ceea398ccee27a34ce9d354ace9afe59ce8a0b2ece5d270ece56e7adce48ed0cce2070bcce1526b9ce0c0558cdfbd8c4cdf7b0d2cdef7705cddb3c87cdc8ba32cdbac8c0cdb6c95bcd8bf055cd4ee83fcd43454dcd3b95edcd359d45cd2585cccd005373ccc52f3cccc52a17ccc205f6ccaf2f41cc6e980bcc67d89bcc640bf6
  | 7, 43 => 0xd660aba2d62a8a16d6279e91d5fe0fffd5f52615d5f4e3d1d5d51448d5c81200d5a1ff92d59f0174d558a97bd556b1f8d5443201d53d1000d52765ebd5220327d50ef428d4f171c4d4e60e6fd4e1019dd4da15bed4d9d53dd4b72b52d4af0c43d4a7688bd41890d1d4138bfad3f59f2ad3ee05e4d3eac63ed3d3e2c2d3cd42c4d3c79162d3c51035d396148ad394c8cad3796d2fd378cb59d3787394d36d52f2d3627602d35f5289d35c34d4d31864d9d30a6a38d2d954e0d2d5e35ad2c7c583d2b65212d28a0532d2824f4dd25d976dd25533f1d24ac501d23c3ccad230adecd22379dcd202c2d6d1f5bff4d1ed9201d1ce3782d1c7e360d18d030ad1871e6c
  | 7, 44 => 0xdb00be62dadc7ecfdaaab36bdaa212fcda868036da833d93da6f878bda611c01da53f26ada50817dda3091dfda0f8701da077b40d9f339e1d9e0ee8ed9be3a16d98f9349d984ba31d95402cdd90ac85cd8efac19d8ed43cdd8d69c0bd8cd963cd8c1b19cd8bf10e2d8b666fdd89b7e7ed87697d8d874624dd857fe23d8513566d848c9e2d8316a54d825c4b2d81c9bbdd813239dd807b160d7fffd0ed7eea344d7e5e446d7db0a89d7d7b214d7bbce97d7899138d779ba3cd7794009d7781e3dd76dd3b0d7539df5d73f0427d734ab98d72eec8dd7287317d71460e3d6d828a2d6d5981fd6be49fdd6a5ff4fd68c982fd687bc3ad6827ea1d679e770d668ef51
  | 7, 45 => 0xdf4022ffdf38302cdf3078b4df130c3cdeab3724dea9e572dea768b3de9849e3de85660ede81e920de7ae4ddde6c73e5de51811ade4e3778de4dbcd2de49630fde3eec65de2da9bade144c05de004be1ddf8560cdde9b88cdddbb390dda28608dd9fe76fdd89a623dd8000abdd4608afdd3e64a3dd29ad5edd2587bbdd1a26dadd193586dd09945fdcdbea6bdcd300c9dcc7a109dcb0b83ddcaf1abadc8c2a50dc735ecbdc656aa3dc47429bdc2af9bedc15be7adc0b5abcdbff3966dbebff0fdbc75a90dbbbbc27dbb7db00dbb4a059dbb4332bdba5bc52db94482ddb812237db79602cdb5e2443db5796e8db3dab48db37e26adb33d0c5db2d17b1db2b6882
  | 7, 46 => 0xe4966ad9e48f5f95e485855ee4854eeee46bd641e425a3ade3fabf63e3c78bf5e3c3d82fe3b7e6a2e3b79e65e398d376e38ea005e37e735ae35d0570e32ad76de3106e12e30df211e2ebbe84e2d1c9bae2d0f16ee2b50a36e2b47a3ce29557f5e290007be28a04cae283c095e2785dd5e26db8aee23f74c0e23a18e3e23704bde233c6a7e215d365e1fa81cde1e47322e1d7b8bde1cdcf26e1b9431ae1ab7175e19503d1e183fb9de1783ab4e169b375e15b3794e1360107e11e3face1040843e0ce20c1e08a5211e0783363e066564ee065c2a8e057fc0ce04e420fe03dcf16e010dfbadfec86acdfe9b6fcdfcfc752dfb96348dfa4a646df831af8df47a5a2
  | 7, 47 => 0xea41b05aea3d9d77ea33cddeea043008e9e08265e9c6af3de9c3c2e1e99d5fc0e9785706e964c3aee94d9ca5e93f5524e935373ae8ff5b5ce8f6de26e8eb87c7e8eac2ede8d41919e8d36004e8c7fbc5e881f5cbe87c89cfe8756799e8634e53e8538ae5e818e80be7d9daeee7bef2dce7bc1e00e7ba37fae7965932e774765be76c92fde761dc12e7590b5ae75621b1e72b167be71fa43ee6fb3f57e6ed44b6e6aded8ae69211a6e6792921e6777e7de645392be6343ff9e6341ff9e6194c97e6156363e60ba14fe5ffadd5e5f17ed2e5d66b20e5a85258e59a4bdce5671822e54da510e542f83be50d394ae50d18f3e4e004dee4c24696e4b2b426e4a63fcc
  | 7, 48 => 0xee94a449ee3b4b7dee2a154aee216c91ee12c54dee091011edf9a4f4ede6a26eedbb694cedb3dddeed8d83bded73f890ed60eb2ced5cd378ed26731fed148f40ed105b43ecfe2e13ecf6989eeccd7a93ecc333d2ec99ef6dec96075bec911731ec88b23eec87d0bfec7745f0ec4bf999ec20b13cec1d0bb1ec0b7a76ebfd3c28ebdf16d9ebc72954eba52384eb9e1840eb9a23a6eb706397eb6d7e7ceb6c59e1eb635f8beb538ed2eb4ba032eb4b89a9eb4a2b07eb44c916eb413746eb3d4fb8eb222eefeb1d9b28eadf4d6eeadca331ead54e4eeacdb883eacca4d1eab44034eaac3b0beaa78c21ea9f9574ea8b3a97ea8706daea7dac14ea72c138ea4e9f6f
  | 7, 49 => 0xf395d429f377e7e0f36a8a87f367d1f7f352ae9ff3507208f333a86bf32a4c71f31ebf5af303c3f4f3031826f3016c48f2fe5873f2d02965f2cfac70f2c5148df2bfd55cf2ad068cf2a8dc51f280ddebf2640f8ef237514bf2348e7ff22dc195f21fbfcaf21bf636f20fcb3bf1e406f9f1e0b911f1c09147f195bf85f1195156f1175549f11123b9f0c05aa8f0aea816f0a863e1f0923e93f08df6c6f0857a5ff07522b8f047ce9cf03745ccf01d6f7df01bde68f0100574f009166eeffe31e1effa4072efe444efefaa390cef95be8def91897aef57b8faef56bab6ef3f8a25ef335fc1ef2e9b0fef19a4d0ef015542eef6af60eeef494ceebccb9beeaf7c3a
  | 7, 50 => 0xf8097200f8037aa5f7f54a0af7eee761f7e94a38f7de38b0f7cc1f30f7bb4c96f7932f5cf7813a1af7770946f75f49e3f75b3d8ef7568747f6fa33f4f6f4507cf6f0fbb0f6d0dd36f6cf8829f6c91ddef68f2ba7f6782e31f66671a5f656ef8ff64a1ac2f642186cf63d8b57f61649e1f6107421f60c94a5f5f06a92f5cb8446f585ad9ef581bfe3f572ac08f54f8727f54a0a26f541762df5387731f531260cf52540dbf517e2e5f50dc04cf4fa1d32f4cf9093f4b303e2f4a8a9a0f49f418ef488d54ef4782ca3f469dc77f45dad56f4589332f43bfc4af42435d0f41c0488f3f22023f3ef0acbf3ea8deaf3e6b4a2f3afeee8f3a8a818f39b7ee3f396896a
  | 7, 51 => 0xfd1d54b4fd03f230fcb525fdfcb0afc1fc81fa28fc71364efc502ed8fc2d2480fc2af99afc27dba3fc235e59fc1ea315fbef57c0fbddffcefbc42e5bfbc1bc8dfbbf07a5fbbcb1d0fb9c1d90fb7e0009fb7d3638fb7b6c74fb6b568bfb6b201bfb53f69cfb50f6a5fb2e4632fb1696a6fb0e3fb5fb01dd07faff0883fafd96fafac98e3dfabea793fabe92b9faac740bfa9321d7fa3ddd05fa3bd79bfa33b007fa25e2b1fa11d0d1fa0e85b9f9f4960ff9cd2037f9ca7459f96548b8f964d1c6f9592829f9554771f9534468f932c89df9208f7cf91f3fb8f91c22e6f8f9194ef8b0eac8f8b07366f8973bb2f8963dd8f8810e90f83c1c2af82350a5f81aa65d
  | 7, 52 => 0xffff0634fffaafa4ffbfa373ffbc9c1dffb58b28ffb3f673ff6b706aff640b3dff4ad4d5ff366950ff320950ff123350ff0402b5fef2921bfeca0541fea4321afe9ebb85fe9bb05efe7e7e7afe69f639fe5fe604fe270f63fe24198cfe1daa88fe0d06d4fdf307a1fdeaed64fd8afa16fd6ada13fd676c26fd66deb3fd533e5bfd530bbbfd23b3aa
  | 8, 0 => 0x128177ed12766fe6126f593f126ac74e11f546a611f4d1ad117fcfcb116093e1111d5c611106cdc71101c9f510af57190f88aeee0f52f7e70ed133ec0ecd7e060eb2ba8a0e62c7b30e532e160de1f81f0db3a33c0d359d660d2e3d660cda57470cd4669f0cc838990c9500f20c041eab0b203b970b15b6280af1fed60ae68dfb0ad6bdf20a9f6c030a3f153309c8d28f088c92c208719fb80801277907f0d0240790ca2a07852a5a075d3abb0733838c072164de06d33f7406940e550626d89105a02dba059994e104be9b5d0499b2c10451cc9a0426a54103e572760346c6ec0327c54502f5fddb020fff7e019bcd0d0193adbd011dc73700f26ece002f4827
  | 8, 1 => 0x26c74c0626b6092925e00859250869ae24c4815c24ba3ed6244d7067241a19e723fc0e4423937e852359e13c220a9a9b2205790021f40ce021da3c20214b2741212bd53220bd10b42085ba6f1fbe639e1f505e561eb180c41e21c84f1dad523a1da3c2791d42c60e1d3ebfa81c7f660e1c3bd1d81c1160c61c02e4e51b54b30e1ae554351ac1d9641a52295d1a44266019edd2a919e4b47719959b0d196939d21917953718b98c20180f157b17c2485d179ba5681741648716c885cc1681b180167ebc1d167506e1161ad833155b070714c25be7147be17a14445611140ddc3213ec0a3313b478a2133606d9131d3b5412fd05a512ccf87012c7ac7e12b53745
  | 8, 2 => 0x3da3a9703da141243d9f9c853d88f5423d0bb5b13ce7d84a3ca8ff913c79d3023c2af9bb3bfb60eb3b8c25f93b6b92a33a4a87f9392a12193889bf72387f886f3860df7e380b1a5e37fc88ca37c16493376a4f6936496b5d36209e1535db239335d7bc1835c89bc9352b3a5934d1c21a34bca48e34a3b43e33c0c90033ac494933740dd133513a60327c9e7a3255b50f31c32ec33116eaad30a6803d30797d6f3069bd2d2ff1212a2f21b87a2f1583e82ee9e7722ee1b4002ea7d59d2df05a092dbb214e2d7c3bfb2d6782ad2cfda1512cf45da32c9d909e2c1c5b082b5379482aa4095a2a5066c52a36041229ac8396296eb02d2900b4f728f2496d27d93e00
  | 8, 3 => 0x50c1bb7d509f8ca3506e3a1a505960925046c4424fed6a864ef5be6c4de98c734ddb20e94dcff4e94d8180284d2f3c8a4d2e4be94cfebf194cae6cf64c50a0f34be20cd84bba97004b550f714b0d46544a1cb69d4a0c99e049dab08a49c137dd490e14d748be36e9482cc71147e5621747aec13b479295b94749554c470ecdb246f3721746e757da46d9577146ce968746cd9c50465f78f8465969df458b6160455fb1d04541e848452bb7f644aae8624488eff64433319843a4cbbe424b4c7341cd32dd41a234a6414c6349412582f040f62fdf409f8ab4408d44063ff1a89f3fd89f2f3f9ad3953eca17bc3e22f7d83e0da1cd3e0800243df0e01a3dad5fbf
  | 8, 4 => 0x6716b47367108e52664a2e4d6608c413655be55d64ede01563ff7f4763e033f763e020e463ce023662df652162a89ff7621b7fc561b3740a61356e3461318505611f665760c081b76091d258608a602b6013f4556001d5a75f6ce3e65f2a50a45ee65ec95ebd6c475e199a5c5db7a25f5c5597f65bcd8fcd5b92ecf35b53dfd65ad310425a5fb99559bf3e1358bcfd2358652e3d5731eb8a56cff38d56cdce4e564fc878564cc3ef563d6c9d5619d07f560409b255fdc57d55b00d5b555e780a54f23f9c5400b90d53fc1e2653fb90b353e9ff7853ad13b6538ed0be537f76e6533d435d5310cae852b2351452377d075223ea5a51f0701b51529dc45123e019
  | 8, 5 => 0x7d57e2b57c3a52057c1b05047b7c8fb07b4367897ab727867a7938dc7a51c30478e4f5a278a93579780e4084779b444e76b73a4776abcfae7673e45e764401fc76374ac775b7bbb0751d0c7d749f06a77437449d73f742fa73793d247278be20724ff73c71e3fb21712a2db970e422b070cd10a370821968706ffaba70227bd66ef5715c6ee525036ecdfb846ebd78496ea16f056e7be1ef6e3ca8b56d16df326c96dad26c8cdfa26bf5ec266bf2d3266be3cd786b3d020a6afb3f026ad542766a9da52b6a7438dc6a498d116a314b076999900369904ec96986998d690b8184690b0d3968b3dea46874221a685bd80f67e36ec2679e3ab867360e8c6722ad00
  | 8, 6 => 0x8f0252678ef8c9ee8ef731fc8eabe4628ea1b5b78e5c135a8e3118c78d8425078d4f66ca8d452c7b8cb80d3c8ca877188c90870c8c53b6888c0b847c8b9a7c8c8b659dc48b3625d88b1d15ca8ac1d32889bfb9c8895dd9a18911bc2488f2ca4188c8f86088c3fb8588a3b6dc8899f1fd881c49d687a84624877f470c868acfaf861b4d85861a5c8185b3ccb18513d73f84fccbd184d0ab2d849badb0841693fa8402ce3783b31a7d838f9fac836cb1a6836a9b7e83490ab082fc963682f7f5b38260f229824f20f6824ebd76816c4ed88130b34b8128f3f380e17818809d616c805efbd880067e947fbb0c1d7f82a65d7f1e4fa97f087fb57dcefbd27db0481d
  | 8, 7 => 0xa022680c9df24a1a9deb9d439de491ff9cee05e09c6b500d9c4dfd449c26fc249c0a3ca09c08a19f9bed4a379bea8a5f9bce994c9ba44aeb9b94a72a9b0e75849a8d182a9a7af97c99f9d8c3999e3acc99661cd89941b91698e639c898c8770b98a7fe4397b7adba97941ecf977c745d97181da9967edfc8966e67f096608734960bbbd995f96264958aec45956af0e495546bd094dbd1b494acc9529492ddb29452b81d94213f909406f9df93ffe5d593d86ffd9364b96b92e1305c92bd460992a935379244de839242763791ffdd0791c994b791869cbe9150519690dec3a29097011990943691902d5b0c8faa1b9f8f9730f68f95124e8f87e3d58f66a91b
  | 8, 8 => 0xb4d33273b41a71fab413c523b401a675b3ef6d88b399a266b37b151bb35ff266b2a876d2b275c1e6b25ec8e9b2061d32b19f34c8b1914e94b178830fb158ad0fb14a7c74b1107f00b0b06ff8b0316723aff87daeafabcd08af8e44b8ae96a897ae08364cadf473f8adb8d1c0ad70b361ad48081dad052152acd99b96acab5189ac584a90ab8e1314ab858806ab7128a0aaea7c7ea99d0106a92e1f67a91c00b9a8ff6b76a8aceb64a888922ba811fe05a7787976a7697e48a7420870a70cc526a6bea662a648124ca643b4c5a61c3eeda5ef21d7a5dd0329a558841ea54e664ba549f6c7a4ef5610a4c9dd97a42a80b8a3dc3944a240ba31a0bdc985a04f7c21
  | 8, 9 => 0xca8c625dca5b3b4dca5896e9ca1e5d15c9ad816cc98e47ffc972257ac90dcec6c8f91191c82a4e78c7fd48dcc7abb727c77d5d96c76b3ee8c66c1ee5c6579413c6457565c613a061c5af49adc58557c3c5825014c5547d17c52293c1c4cca2acc492f2f4c2d474bfc242cba7c2157f87c18ac36bc09467eac088584ac026c9e4c02126d4bfa320febf942fc8bf75efa6bed51344be769f18be2c3e52bd95ab3dbd880469bd541193bcc844cbbc79815cbc41653bbb5f66ffbb553d6fba8fd8e1ba7a062eb9fc0058b9c192a0b940c30cb8b93da7b7f96484b7f0e2c8b7acf0edb7794bf6b772dcf2b750509fb6e02c80b6b375dab5c668b8b57d0e0db536f93d
  | 8, 10 => 0xdf35f6a6df0b1436defad26fdeae0fc1de9c7c68de7c5035ddf5fcc6ddb2f137dd44ebefdce9ce0ddc851221dc5b1b28dc06615adbff73e2db747efcdae1e332dabcacbbdab6ff36da70651bda1ba67fda025fd3d982c8fbd963f390d8fc9c9fd848c9e2d80e38fad7cf11d9d7c3a15ed7c1c93cd7b2eb4bd753c3f4d6dad02ad6a4388cd69e5019d64ef1c4d6363344d58f793dd4b4a79ed45050ead3f99519d35f5289d271ba71d23eabb7d1c37e0ed175aa0ed118e234d111535ad0bc3a17d03a22d3cff609b7cf7791e2cf54f589cee4c42bceca0d03ceb7c1d8ce904c00ce16f6e3cd79adfbcd52d7cdcccd458fcb694c08cad7f953cacb121cca94fea2
  | 8, 11 => 0xf303e5cdf303c3f4f29f8f19f29bf981f28c5bebf26d989ff24622c7f2084b3af1de1c4af179c596f0715766f071128befb5a3deef7f27d4eecba126eeb98278ee9b0dd6ee9a4055ed6bfb6ded6973f8ecc677f9ec9f0221ec663512ebf3dd49ebeba476ebc5bbfbeb5881baeb500845eb406b8feb1c83beeadf4d6eeac36ef1ea15debbe9f6ba3be9b88a37e9a376e3e8f3ed30e8dba282e8a9e5dbe892c0b4e78c552be76e1fb8e7125d9fe6c3db03e6a45857e68136c5e5856fa9e4bfa865e45de151e4386609e3cc9162e3a3bb46e286305de27df1c3e2182b15e1f09bdde1edd638e1c02f6ee183f5d5e173acfee010dfbadfcb65f5df9a4d5adf5c7d15
  | 8, 12 => 0xfffdfc59ff33d146feceb7ccfd76da79fd533e5bfc4e4806fc453af5fbcfa734fbadfa39fba0a51cfb3c38d9fb34fe8ffb32252bfb1f7172fabb6945f9f4960ff98cef47f8efc2edf87f3071f8437cc5f7fa7a3ef7af6be0f4ed8e48f4da989ff46969daf3caa704f3c7c4c5f36e4cfc
  | 9, 0 => 0xfe971ab2f92dd199e5f2c308d43a869fc708d5a6c68acfd0c43bc065c02871deba47a138a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec94e31041e46d9577144efaef6448b58423e51fe3b3d084ce73ba45360358f846f242a74e0196926bf19570811
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa0a0a4060000000000018000000000003c05884540e40000000000000100000000324413a8c0a0a032006058841406400c0ab062a02805816210503900000a2a98809800798c505054000031080804605cc6050502900000c422a07181000004144c201003108081c60400000000184133862a02052016358c50505400000000000420959560c540500b98a082c82a00000000000e1040000080a1040dd92001620500800c62828298000158105093010032820a12603480694141500028c229a84a00f314152105400
  | 1 => 0x31080a006041e560c5405008000018a64103000055110d301e4a82a420a8000062101048c0800ac21220980800c5531013020000000000007d9210162150020aca2020320076514500c54024ca28a018a8040045140314c0a820d29082a00764c8058c94000022a6a082600004054c414c03b26202c62a00735415210540080b108280c8005d06941415003828a28062a01405884140e4000029a0a212602000000000001400ac18a809817318141406400c6310a0a0a80119560c540500ab862a9080a010014c52101302
  | 2 => 0x40b18a6040041406038c0000c09080718000149520c5302000000020220c004040a038c000000000648818000045041201000820301c60000000020288080020a908298000000500c5202000008a882402000000041440c000012a82100801883040e302000000001420c000000000002628c029262a01764c8058c9402000000aa0a407c84141640500000c0a98829800018453509301ec202628048040052016404c0bb26002c60a01670c54040e40200000208984020026544434c040062a90809810018553101302
  | 3 => 0x302640046040006454038c000000212071008000003802201000000001c20c0050548414c00008c82c20980000001050d201000000001c206000000e048800006098009181000004040e200002280b18a6040000006038804000020280101000001500e20100230a498a60400000c500880800001a820900001883040230200202a420a6000031402028c08000000062883000004050520300000848244020052548404c08000000000002001943140230200102629006040000000000004000002a0710000000058c5202
  | 4 => 0x501c40000104c9320c00000018a01100800191500a300000000b21a40200000414248040080a0a071800000603812300000000000c20200000001304040000000000060000005841201002300301c6000025494038c00000000084083000c5520c1302002320a0146040000141410804000018a80901000c5008123020018a8081c60400620c1300c08000d28262180001180080a302000008281c4000000109018804000021228100800004540e2000022a0301c60000650c5048c08000028a8610100000454c0202
  | 5 => 0x6298840000164d4008c08000301407180000990590530000000a682040200324d4214c00000029208100801814140a300000000101c404000014c104804000002c809018000035441201000000000a208001040e048c0000649900118100000050062010013262024602000001642480400a2a0a6418000101314023020031aa0a0a600000004104880400ca98a4098100000314c0202002028a81c6000046541314c08000001c09101000000000000b003028a18a604000010102880800a0a98829800000000012106
  | 6 => 0xa62024040000150014804008c9800518100000324c820000182600146040002816404c00000d18a091810001a254c4300000820501c6000000041414804002080c09180000993100e300000000300440200460c5028c08004c82c80981000d915480302000000000001400164d4028c0800c428a80980000005404120100318a2a026000026540314c08000000409101000000500a202002028a988600000010900880400000002688300000054122020000005024404000080e048c0800000820310080101314c4300
  | 7 => 0xb24001c604000001442480400001aa01100800414140e30000000000822080000101048808000001c09100800000180e200000aa2a01c6000000145424804000d2908098100006059053000018a0101c604000000001841800000006408300000000000020000000202212000010d0488040000292281008000e0590130200000a6a124020010406028c00000702c8298000181454c4300000002600c402000080a038c0800a6a98829800011431402302000000008220600000164048080000212209008000000002106
  | 8 => 0x809924060000114008808000000046882001814140e300000000a01c4040032505320c0000caa024298000181521053000000084898402000280e048c0800a282c80980001151040e300002322081c600000180a048c0000ca18a051800000a058c53020000082a08402000010931480400000000508200000354062010018a0b20260400000d541080400c498a07181000c8058c93020018a050246040000114018804004a98a60181000004340620100000a42024040041416404c00000501c091800000205901302
  | 9 => 0x8a102404000014c4148000001014091810011831402302000000900c402000005114080400828140718000000510c820000000000242020003816404c0000c02926298100101058c530200000a221a4020000105018804000021807100000004540e202000000700c4020000100038808000021805101001814140630000000a08a04020062141414c00008c82c629810001a50505300002306281c6040062105038c00008c88203180000000000a1030032a629006040000041038804000020a091008018931402302
  | 10 => 0x1420e0000000000000006202c629800001a5310130200282a018a6040040548304c08000d12a62180800c54040a302000002081c4000000080038808002082c82980001944040a302001320b1826040025406038c00008aa020718000149450c530200328828146000031514008c08008a81407180000952500e302000000882040200354d4104c00008280c05180001884540e30000000628244040021016214c000082a8880980000c53508130200000030244020065002048c08000020201101000d905901302
  | 11 => 0x3126282460400464d5104c000080804071810000053105201000140b20260400264c0048c080000000428838000a05905300000008081c404003140a038c0800caa0a071800018532002302002920b18a604000014c048804008c2826298100119524c530200312a0a0a600003140e048c08008c00407181000150500e3020021aa620a600000000001840c0020814091800018c454413000018a649906040040406038c00004c98809180001154140e300000348a9886000046540314c08002a80c071800000013012201
  | 12 => 0x344a9806040006855200c08004c9800718100101524c5302000006201c4000000100028808000d28a64181001853200e302000aa2081c60000454c5300c08006098a601810018853505300002324201c60000604c5008c08000020a071008000043012202000342081c6000051544404c000020a2a07180001191040a300000002a8044020025441038c0000c098a0718100188504c530200312628146040062105018c00000000a02100800000480220100000a22124020010505028c00000008262900801193100e300
  | 13 => 0x12a8281c60000620c5018c0000ca18205181000004350c20200292a420a6000050416414c00008c98a01181000550280e300000008080c4060025494104c0000a0a0264181001883140e300002828a18a604000014c40480000c2a9060981000004500e202002900b20a6000006915300c08008c98a0718100000314062010022a62900604000010103880c004a81407180001191500e3000010a4201c60000604c4038c0000c29a8409810000031412201000b260024604005354c404c080000228629010000015012201
  | 14 => 0x34208246000046495104c00000d2988298000181314123020030a8080c60000464c4028c00006298805180001010080a3020032a2081c6000020016204c0800a6a9880980001854040e300002028280c60000564c5404c0800ca20203180000c531012300002020501c6040050416314c08000021a01100800004100e201000b26001c6040015505038c00000020286101001191500a30000310629886000046006028c000064a0264181001054540e30000202030146000065509310c0400c422a2098000000000c1107
  | 15 => 0x84a0a4020001816404c00002c82c809800019401812300001024001c60400000c0048808008a82c20980001193000e302001926a10260400464c5028c08000008228100801813100a3000020a0b0826000046480038c08006402c6498000101059053000000084a1a4020040541314c0800c098809180000411540e3000021aa62026040040495310c00008a82c6298100041520c53000000080024404000010d314804000d08205180000c0058c130200034a420a6000010495038c00000020a01100801813140a302
  | 16 => 0x822020000081200808000028262100000004048120200000002122020000041028800000002c829000000015480202000002080c40000001414148000000218011010018835441300000000011a2060046414038c08000000082080801854040a300000008a192404000011430480800a2a02641810000045402202002028281460000164c0028c0800828aa0718000105520c530000310a6a026040006855300c0800caa0262980000c932006300001320b18a60000464c5404c08000018a80101001052540e300
  | 17 => 0x4a9884020000101214800000001407101000002500e200000000001c204000010404880400001a803100800002040e202000004281c40000000c9018800000021a8090100000324c8202000000019020000000c9028808000020a641000000040406200000000020a2020000101028800000018a071010000000012102000008281440000001014148000000228031000000041406200000000b2024000000016104800000028264101000000008010200000a09884020000085210800000018a60901000001500e200
  | 18 => 0x4a0824000000101324808000018a07100000004340620000000a621240200000d4018800000000c0510000000000c510100000860244020000115324808000000c0910000000104122000000086a184020000149414800000012a621000000000002102000004080440400000c1038808000028262901000002540e200000008681c400000014831480000000828490000000520c1202000008a01c402000000043040800000140910000000525012000000020a0a400000000030040800002908290000000304c0202
  | 19 => 0xa81c404000014121080000001a84290000000104c5200000008a9004040000041214800000022a4290000000314c4201000006280c400000010d0288080000288809000000015412201000000002420600000c52008080000000620800000000002101000004a9804040000000434404000021803100800000590d200000000001c200000011520480800001a809100800003200e202000008681c402000000014040400000aa60101000000000e101000006001c40400000c5204808000022a621000000030402202
  | 20 => 0x8a992400000010941080400002928610080000454412000000084a0a400000014532080800001a801101000000010c10000000628244000000148314808000008264900000003500a202000004a88240000000850488000000190031000000053501200000008a9884020000000028408000022a629010000051501200000000b102404000014532080000001900710000000454842000000084a024040000000034404000010807100000003500a200000004a0044040000095038808000000080881000003140a202
  | 21 => 0x4081440400000c404880400001920710100000404c920000000648144000000105314800000020a42900000003000a202000000b1824040000149404808000018a6410100000058c920000000629924040000041430804000002c4290000000304122020000064902404000010132080800001920910000000000c11020000020a1a40000000c8008808000000042080000003140e20100000002022060000149314808000010209101000003140a20000000000082020000055038800000010a05100000002500e202
  | 22 => 0xa6a0a40000000c402880000001924290000000310122000000062a1240400000163248080000212031000000035484200000004280c400000010903880000000000808080000404c12020000000022202000010d41480000001aa40101000000590d202000002a01440000000c5434808000021a011010000035485200000000000a20200000c9038800000022a6090100000404c4200000002099040000000c1028808000020a64900000004340a20000000648044040000109310804000021a071010000025006200
  | 23 => 0x18820200000000484000000000828800000000085100000000000c200000000043440800000008488000000000c51020000000082200000000042440800000000508000000000c8102000000009a20200000d5048804000022a6290000000058c5200000000010220400000d520480800001a84090100000000c51000000084a18402000010903880800001a820900800000010d10000000000a22020000000324400000020262900000004240220200000a6a0240400000004004080000192091010000035441200
  | 24 => 0x4304040000000648810000000101100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x400
  | 5, 0 => 0x741c02c1b0681906017058070541404c120441003c030380d0300002c0a0240801c060140400c02
  | 5, 1 => 0x30310c0030bc2e0b4080b02b0142a0a428000270981a010250000200003090230881d0842007c1e
  | 5, 2 => 0x1c3d000080f03b000230383a058390e0370203607c0e0101e09435060340201f04816074280cc32
  | 5, 3 => 0x1344c12c460904a01c3d12426120470c44611444070430980407c3d1082810400100000502a0fc3e
  | 5, 4 => 0x160f41f
  | 6, 0 => 0x1384e188611804e17c5e1745c0384616c0f1684f1645815c5615405020540dc53148511401a13c4e
  | 6, 1 => 0x1e8791e0691dc761d41d1d01a1cc721c4701bc0e1b8261b46c1ac6a1a46819c661940f1905b18c1e
  | 6, 2 => 0x1801b1ec8a224882187b21c8604c85210832081e204800787f0145b1c46b1f87d1f07a0687b0147b
  | 6, 3 => 0x274372709b26899260972589513c941ac93068921a44e244262408f2387b0f48d2301b0780522c1d
  | 6, 4 => 0x2d0b32c8b1148b02bcae020ad2b0ab1ec37184aa2a4a819ca725ca6020a52908e28ca2284a027c9e
  | 6, 5 => 0x13cc831cae318c5310c330894304c02fcbe2f4692f07b2ecba2e46b2e06b1b05b1d4692dcb61a8b5
  | 6, 6 => 0x3600835cd63448812486354691481e350d33481a10c1d344d010ccf3381f2187b334cc32cae328c9
  | 6, 7 => 0x3a038344e737c69398e503ce41a4e3388c9384e037cb8378bc1ec87068971d0dd1e051370db368d9
  | 6, 8 => 0x1887d3c4f006ca53bcaa1ec5e174a506c653b8773b4ae3b0eb3a8ac1ac7b250a438caa06c773a465
  | 6, 9 => 0x400ff1f4fe07c1a1dcfd3f01b16c1b3ecfa3e4d92d0f82ccc13dcf63d4f41c84f158c12f81d3ccf2
  | 6, 10 => 0x1490307d09420be3ac650741d41c1b388a1020dc3ec6541869324ef291051f4fe2b50440c1d40901
  | 6, 11 => 0x4581b40ca0455142b86b42c1b44c1e1447b32d121c911440f143c650790e434670207a4306942d0a
  | 6, 12 => 0x2192342c1f489211ecf11c8c52c92030d031f50847d1e4751c4351b469194607a0381b45c1d26865
  | 6, 13 => 0x21928459273c103138b62801a03c8e06d26308a0470c101c1b3b9251e9240744e2dcae290b906c1d
  | 6, 14 => 0x4304f4cc0b35c7b4c8614c5303c52f1a5244b895138e04b51d4b12b3e4f041ce00992a290954a465
  | 6, 15 => 0x4f93d4f04e4ecbe078f0098133ed1e1e8a42809a4e9394e07a4dd361884f4113506c43250cc1e934
  | 6, 16 => 0x1645251857514aa210ff1ecb0510ae07523294ce50d42194695041d3a50f4a852139401c81b4fcd1
  | 6, 17 => 0x3c0fb2a80753c081f54e1ec775094d3b14c1a4413314b1e8f13094a3ed495201b01c5b1386b21547
  | 6, 18 => 0x13900558111f9035550f121543c5532a84e5486e479013047a3f0520981a3255113c5806cde540f2
  | 6, 19 => 0x308985741b1ec650e0691955c2915b569591ec4f1dcc91d008099582c40e1904f20c130755706c7b
  | 6, 20 => 0x5a9695a1673c47a1651c3c4651ad665945b1f408590380756330d62584f5580861395f078523055e
  | 6, 21 => 0x2507a0381d4281a39ce61893d2f47a5b8b65b4051396c3c4e7280931ed6b4f856209290686217c1b
  | 6, 22 => 0x20f910c741a41b37d5139ca025572430b11dc6e3c87b0680e021711ed701d87a0b8ed3c56f268b7
  | 6, 23 => 0x27cd3488595e07b021773085b5c576311751c13b3e08c1dcae13d395d06906ca05ccf1138a51a4a0
  | 6, 24 => 0x1a97d3bc1a06d7c17865175264887b078c3318c53c01e13d0a5ec5c214621a57a281415e4863c0e7
  | 6, 25 => 0x579851398413d1743d833b1821a465014523047b1cd810386f1ed803997f23869290ba5397e50440
  | 6, 26 => 0x21cc629187138663a025078f11d06550c8b07d1c244086180716c7a50c8d0381a18005138c11a41d
  | 6, 27 => 0x635311a51606d471eca406ce21dc1b2901b5b41d630d324c7a2a85262d8a6244f268cc3c98832437
  | 6, 28 => 0x6d953c59415193648912c9912f8613f8415385b6418f3d9036217d250b859896550f82b12c638fb
  | 6, 29 => 0x66d9a33c384d41e38ced3499940cf33441b1056a1241a3281a255981453e19c69345976589330456
  | 6, 30 => 0x459a006c1d3901a3448613d9f3447235d9e1387b1ecc116d03674e21881d350a0194df6704e478f9
  | 6, 31 => 0x69cec1acc33a4a169872144f81a426695a468da22c0863c87b194ec094a4181a14bcd11646e16c52
  | 6, 32 => 0x781a4c57b315ab0991e6a8264993d37da93d8b6344a413c25338df58069489571a41d13da8388f1
  | 6, 33 => 0x1486b6cd05218a710c676c900181b16c04e38d176bdae1a41b489ad211ac1a4f007cd950c5b3b14d
  | 6, 34 => 0x745a1ec4f1881113c691edb8548596dc626d9226d41e6d11643d6a50d0104062118082c0fc30543
  | 6, 35 => 0x3edbc1d8690741b660e26ec1b154054ac5942c25219ba038f04409a4a0e42c1b9251471010002c59
  | 6, 36 => 0x470cc219c506c4e7104f70c4e40dc2585c12502619c4e3250d4f10c5b84f18dc06fdbe4f47b6f51e
  | 6, 37 => 0x6c8c491c95b40527c1f41dc855d741890071c1e165c60690d2912a069934a0841381b294773ed8f
  | 6, 38 => 0xdda102d1d730a706cf11045b2dcf1325341481a078592401b1e85b1a056265cb020ae06c861a5ca
  | 6, 39 => 0x1a4f14304f74ccf7481b7448f5d4a01047a2893d7402673d6d4e52f0784e3f869739a1074bf734a3
  | 6, 40 => 0x7590a01d0c37c621a53b138fb02c62164f8755a81490325da7268f213d03488ab750690785b510ef
  | 6, 41 => 0x6d545e9dc76ccf17c6913dda505d939cae31157760111a477069745207675ca021d0f2f04e13cf9
  | 6, 42 => 0x1a44f06dde0e15806ce32e0371cc1a51caa774612e460339b41c808054960796816c1b1e8a03c0eb
  | 6, 43 => 0x387a13de250922785e06b8a438c6e1d4432a8381ec652d88e1ec1a77c46168b70786533c940209f
  | 6, 44 => 0x6101a79de67957a5980e209291a5d86b94306cc1038e21946917043304f37907b7348c3e04f069e3
  | 6, 45 => 0x52ded16c99428871957106c6a3056d2c1ec2b893291eb1f4081bdea13de94c4e27a0621a067614a0
  | 6, 46 => 0x3047738df2268691d0843c5f1250de51df00dcc97bc595ddee42c0834c1d62c7b38c522f89f4749a
  | 6, 47 => 0x3c45124452165035ecf81c1262b9f407df348ccc1951c364aa078583cd7b1385b06c4e5c8f01480e
  | 6, 48 => 0x34503069a303d6d2145b1ad2639cfb32da92685953929069272813106c4e3890c3e46906ca57d440
  | 6, 49 => 0x1641b3641b079fc16c722384e7ec8e7e80f1a4c97e51c7e18616d8021d2c7dd57639f64d8c15017b
  | 6, 50 => 0x3acb04a826304690791e7fc4e4286b021fe6201b7f457389b804c692544f16c072d8f14f01b72477
  | 6, 51 => 0x3bc411e8501f4b613c0468c261ee002450740d431055e06ca01481e2dc437bce204c651b8084b092
  | 6, 52 => 0x64c8606c7b55c0e37c7e5a19663d312c076020c36541b0b94f2806780dc03247b808ef4f81e80458
  | 6, 53 => 0x4608650c468320b8287b8253c48d6050cae1ec94074864d4e3220680de085b8fb81e067ca0509a04
  | 6, 54 => 0x6e0e19c4e1e8255888c1a60d3801f074592901d3b4ae27cfb2681b1581d02d500688651c1356c98
  | 6, 55 => 0x3c4bd498e206e103d51c83c6217c4f2682550cf70741e37d67250e72a8695b55b1884e1e98542ca5
  | 6, 56 => 0x4c16a148cc2b90a6ac9a6e96e4de121885b020766a12f06dfb8444e69d0c0bc652f85b6981e1ec1b
  | 6, 57 => 0x138465045b0f5c10dc325bc1b1a56a4d8521ed0c744911180855dd706c693253b3245b18005218c4
  | 6, 58 => 0x1b43c9175da154a1791dc6927d431ec7b2301d06cc206e140141d21e13
  | 7, 0 => 0x69418906525c8d1a623372228862007a1f55cf187a1d13a1c86ca0868a2866180787b85e1618837
  | 7, 1 => 0x26a2d389773722c138948ae1b8a852324562a81e0dd5e858a221a2907a2813a271de260de254fa16
  | 7, 2 => 0x7a388646587a1f8de361d8978d5778d2338c90306c6525e318a230258848bc1e87c978ba1b4dc1b
  | 7, 3 => 0x5aa298f4ae8f8520dc768f4f02ce178f03755e118ec528e81a4dce3860a50784e8e4774789788808
  | 7, 4 => 0x1388d27c1e928622801b926488c1a157a4791a453061f0785b9101e578a590e429064047a3f23476
  | 7, 5 => 0x27c1e8b8600de419412293e2b9386586d419364c1a4f81964b40c1e4dcdc078651d04e8d05b1962b
  | 7, 6 => 0x3261806e1b27c521d95e158a51a41b1964895a5590e3d0dc1b20062944871ee5425e53326529444f
  | 7, 7 => 0x1a45b8a8971661f9689196437920f0076412387d3ec96924848f5419601d07a571389f069570dc4e
  | 7, 8 => 0x1de288d26516e169901e89a63686620684e66e6106d039810f0dc373e0372fe5f9781d9765c96e30
  | 7, 9 => 0x9a50313e3d9a097194b7965379544e2917799cc99546e976661d8a58a4ae8697740e1b1581d0dc37
  | 7, 10 => 0x2fcf99be4142a402463438c0e9b86216d3716c9615862904800de6d13a1b27e6c85e6b51e6a8be40
  | 7, 11 => 0x991579d6695f1370788707a2a4886538a748ce111f465326739ca65986349c50f858659c2224c250
  | 7, 12 => 0xde7b3c09f92c879927a0de799e14125077138629dc376c8746c81e9d8373725030c1e5de311964f
  | 7, 13 => 0x3889728a4c1881e13e2b07a3d25e81324f0a027f9d67b5dc8d0de7e078879f67c25e591ec569664e
  | 7, 14 => 0xa1e8627ca8a14568984e94c088b4693c21fa101e18181078651941e4de3d1525607a831c81e0de82
  | 7, 15 => 0x9701e8a28b9fa8a1b8a4a267b07a4a8b26f19630a22433e01d1946950624078b70681e02065380bf
  | 7, 16 => 0x7a614dc0815a27180bf0781e1595e1a68e38c775068d2921b21e8c38a415de608ae8313c1e4de1b
  | 7, 17 => 0x2aa421da9021e882dc4e0389a990c39649403a8f87c699922686c653c55e38865078b79ee5d25c56
  | 7, 18 => 0x7a949f81ba4e1f90e920791b8a06225c3721c3751e911486060c1a3c0e279a408d41d9ba7019537
  | 7, 19 => 0xdc9788c0e1884ea6a991d0aea601b8fa6e06e1b87e160695e07a970788d962961396a13a1619695
  | 7, 20 => 0x7a2206a4d1d88713a1d1dc1e38e9306c7406e9a2529ea76440de8907a9ca6ca0292999dd3729177
  | 7, 21 => 0x1a6641b8a551e42a022f8647b7bd57138fb07aa09ac9fa7e6837c1a87c1ea2658304a087e2886d37
  | 7, 22 => 0x38a9ba954151d56891419066f1d21fa92a330e1e13860a1c59a8a482fe300de1b50e1f30ea14c227
  | 7, 23 => 0x1381e2dea8a9ea6a20f819655930658808e13c5b13a418c21b8744e06c51196919b8f095076898f8
  | 7, 24 => 0x16cf092a9a1a6173e2ab28a3d1666519547144379b84f66e1a7eaaa986a986c7b5aa642fe6498ce2
  | 7, 25 => 0x38a6216ca407a559915e944529f62e9e64340e304dce2a28658663dab6939bc7497eac3c45b86c6e
  | 7, 26 => 0xad6110de9c07a1dad07b28a641eeb30de2dacab19b9308bc1e9201e86a5413eb09bc1e14aafa02ae
  | 7, 27 => 0x19e83078f01cab93881e8a8769ac972341e2907bae19bade2ead85630e4d5dc74a8a4813eb521c7d
  | 7, 28 => 0x8fa400787b888e29967c9455e8741e861fa9bc69a8c1e866bb1886589eba3c0374de1b8ac7ba94e3
  | 7, 29 => 0x2dd1b68261a509787e203ac371384e13a23189ff428962fc5b9061a078624debc4dc7b06d038584e
  | 7, 30 => 0x244970781b904e20789fac17718a6638e5506ebe94c1b9c211aaabd7be4c196a71a5225063089a87
  | 7, 31 => 0x13a4389c1e7304e86c1ea681d1888d8655716c4e138e228abf1481e8aa8d1ec6940d032881b92943
  | 7, 32 => 0x998bf078629526fa80b74f85b1a465b023c25c1d2341e294f19144e888608b4670dc8007aab18a61
  | 7, 33 => 0x8a8bf966c487e558b81d8b6a213d374dc1eb0ec23c0f1906c11ba1f06c1aa124a86e2930e4a07808
  | 7, 34 => 0x1bac8218f8a5c1a8aec7988690381ea025018a4825e17a0e4c18837b1a9a9841e37ec57e88406e1a
  | 7, 35 => 0x9c61aac4653c2340386918a3d906cb14937914f025ce238e80a729a30c62b2aa79f4c990ec91387b
  | 7, 36 => 0xa52303c0971a51b2584e86c7b25c1e13a229f2b10decd87d478b6588651e47a1f372a03ee1d996cc
  | 7, 37 => 0xae1779ecf00dc5993862b3e998704e976438b80e966b619c5ba6487188f085a84b38379d4b78b46e
  | 7, 38 => 0x99543388a0138a21a6b08daa4a72d1194e08a62607a9a89ed04781b13d438d037078763e0a587c59
  | 7, 39 => 0xb1d370de8c18a940dcf057a5a87e374de113c008a751e9c2b41881e0781ea22a740e2715a4a06caa
  | 7, 40 => 0x8987b8a45987a4ab522025e16b4cf8219579501e4de28b4a7e9600803a2a994651b86942a2b29465
  | 7, 41 => 0x6e1bb101e8acb71800e4f81e25e2e07a3f27d57b54a29061f8f55e27cc929655940c99214138e60
  | 7, 42 => 0x9913e03a4c06eb3a227f32437a5d1e196540de6540ed88bca2b5e9ab5a4313c7707ac63886e06d77
  | 7, 43 => 0x1384e079a1a6056966b93c065148658b5300de213241d3e07b994511941aa30e294ca41964c8f45b
  | 7, 44 => 0xde2b138a28d07b3c01b57a641dd4140c964784e57a3402250078f913aba90a1d18a59078a007a2d
  | 7, 45 => 0x994b70793e1d81b90a6c0784e846419ac0b15aa43c6648583721080196116864b020a49010f1ded9
  | 7, 46 => 0xb695e950761c865291038bc1e21c1e48a701ba608ad771968107856a72731a6228b62a138a587452
  | 7, 47 => 0x684749724a1a4652881d3e680079560dc7b578622581e57a1f07a2d0ded49056aa8ed25781b1d285
  | 7, 48 => 0x906458b05b8ac6e7ea2613a168badbb3c6202c37069030781e86c775dc74990a20781e9e01e3c0f1
  | 7, 49 => 0x8c4698b41e30e814dc65b297719651b3e28b00809fadca886926c8725d41194968f6401941e16c9f
  | 7, 50 => 0x8b837079308c26f40c672121fb54729bda116c5207aa68f0f80dd03304371de1a27e4a1ba6e07a70
  | 7, 51 => 0xde1b9fd1e9b80b18add9ee70578f887e9d89ca485a451eca42696aa6541aea180207455c9414897
  | 7, 52 => 0x4fade282dc1ba1b13d411961f90459866294deb8930dc50641b3a9616ca007937195471666b258b7
  | 7, 53 => 0x3a3085c4f2a8659ca308621f1d1578b4582dc868bd37b42df1a63407860322612b8c8478f08bed1
  | 7, 54 => 0x5dedf0789f21c97296819107d0dce32aa6616c600222a13a6ba56378c46e9c0591381e89ca007a6f
  | 7, 55 => 0xa8ad613ede90c87a3465898a28b84e07ae140ea74dcdcb8008ab8a48bc8d8a452860f18589740c1e
  | 7, 56 => 0x4de1686ea13888e3061f9506506a1725c4f46c801b86e88a3f88e40b6c1b13a1f13c5416e7bb0c9a
  | 7, 57 => 0xa28f03246e0de9907a3b684eb180374dc1e020fb13d47068f806e8d906d78d076b88f887a1f9e2b0
  | 7, 58 => 0x8ccfb506489055e6861ba407713897039373888e2fc7b164b73e0a540e3d9ea11194ee078ae37c4f
  | 7, 59 => 0xb887694eb58683786e270de610dc720741e944bf55c1b2b9039bd1e9441a200801963229547900a2
  | 7, 60 => 0x4101e40c5b1dc4ea02162947d27c375aaad07a163e0372821b3ee4d2008019655196648685925e40
  | 7, 61 => 0x3254740c1ea0e76b8e2a878e21596a0dd0625e42a15a19be480784e5f1371c0c9578562dc1e9247b
  | 7, 62 => 0x984f80781b21e55258801956ab901eac22c27e4d4dc371947485c1e8663da02383887b9046999216
  | 7, 63 => 0x6e1613ca407a1b3261b4fae5964e31890fa68f99a10e1941e57a6e27c084883718a3e0debd1a484
  | 7, 64 => 0x25eca986162101eaac8d0dc5ba486525c1e8dcf913adb1a4e2078975de50904dcaed7c06c1e844a5
  | 7, 65 => 0x2821b13a80166598ac5b254a438a1e15a80954624de4f138f14de2d0787b9781e858604dc6290537
  | 7, 66 => 0x9141e13a59138c30dca2b0d21b343790c69b18960dd0306e7b07a1b89a284de6407a481d81a1f497
  | 7, 67 => 0x8f67b37e2440c1ea081e3b81ea808006e8e55e645787b0dc8d86c6907a404281e21e881c859aa81d
  | 7, 68 => 0xa7c9630c1d13a6e218e38d4659947ba861bb84971b4e28d94318a862a06025c1e51c6589ed7a3122
  | 7, 69 => 0x27e1b13d7787ae7a66254c2a7b821b954f0964a040c621803725c654dee686c653717723454a20ef
  | 7, 70 => 0x412c5148b7a221702c598901d9eebc0dc628a27eb2c9713e334dc4e29087a641b0786289a8d9a932
  | 7, 71 => 0x7a38a04978f5412365a1821f06e169fc97a10fb8b21b372da66c3725d37268a2074624dc94866be
  | 7, 72 => 0x888c98f65913ed4a7a1b3e1410de1f8741e079472de9650c37930a4194378461b3250f988f0372cc
  | 7, 73 => 0x87d771eea907937920653706251c1e2441e904652941e8785ba021627c9788c74292289fa84078ae
  | 7, 74 => 0xbaa4f18ae91601e1586555e7ab12e814c77b4ea68be50ad84e25eb940c6293037b046291a3da241e
  | 7, 75 => 0x2884e8ac4e8c22787c7b3ee1d182809047b15887079571581b194658b6162101e244378be210dc65
  | 7, 76 => 0x38a1827e5a3c2cda02522de780deeb92a91a761d194972381e194a489a2d324b78ac1b3ed4707a59
  | 7, 77 => 0x324a889e5f1801ea504eaa5030de9a288379bd57280978b96a952480dea28a4a087e949229b9bca5
  | 7, 78 => 0x6c6e578c8898a28c01b2341e9f86dbb01e0784f38cb706e1f9621f06e289fa198b01e1bad0a3078
  | 7, 79 => 0x25eee55ee5946545584e3724a86e5907a480de1e18abdbb41e86eca9ba37864f040ea21968099074
  | 7, 80 => 0x2361915a241a62f9601e196841890313c371da2e8685187a925f217b00e2a2e27b481e1ee3d0787d
  | 7, 81 => 0x21e2fa0a511941e8688db0e96a401e0deef1a6218c0dc21d5e96250a991e5784e9be5a06c651da64
  | 7, 82 => 0x14a482dd22956894f81b57a1a0de2a16e1ba00a06ca64074b406e438650a0781e1d2271881d14a80
  | 7, 83 => 0x27d5e578658b01e1966187c1b38a952a8a0326552fcc30dd039e8849b81a25c9f8d0b706ae09047b
  | 7, 84 => 0x78f807a3025e548a27e07a3f86465acc1e1644e37c3791aed13cfb1ee642361b8f6281947b9cc9f
  | 7, 85 => 0x1e0f8915a189a590781ba326440c968aa4355c1e194b7a461f87c7607977ba8d63c03786c1a866d6
  | 7, 86 => 0x78f01b44f159a14c259194c38581e07a2fb96582dc9a3c0c93e0378a69a2546e252614789fa68df
  | 7, 87 => 0x86a81b0ef0196cb914652a8fb1886730c1e13aa55f01b5790302e51076dd18a649b86013eb7158a4
  | 7, 88 => 0x94077bc25225c1b87c378789f13a8cb065885e2f8ce1f296e12024b1393790e1b23670902e447865
  | 7, 89 => 0x9f61f1ee26ab487990560de82ad62d13c37a4859b00c33e22d2dcf89641e4795e0788713937ae465
  | 7, 90 => 0x1dc65a9e6e290c19ac5b87c8613a8855a16b581e1d219862859963f06e9a3c103a15431966ba0065
  | 7, 91 => 0x5aa323c16a86a2b06ecd0741e9b8371d29d326203e4e2078f03c496b6ce31381b9c8a485cb7afc95
  | 7, 92 => 0xa001e3c2a1906a6ba81e9c67e28903905b21ba6e1a63494ca8b4c1e962c70dc8787c1e3e09525ce3
  | 7, 93 => 0x2940807a4307a6125a9c3c44f20137858bf15884902d987c0899ad6068b714abb3e4c8858b7280e3
  | 7, 94 => 0x9ba7b8aef1326718a27e202518604e644371dc3740ee421ece1ee65078f61ca451b6940dd37b223c
  | 7, 95 => 0x8fc4fa981b039a1b64591a41e4f87ba088d40c088764c8f2e4b70601448099e1a13c69900379c4e3
  | 7, 96 => 0x864a43240e4dc62960a225c1e8d04e8708086e81bc4699ac5b1dc60a96a513897194c39a2720def2
  | 7, 97 => 0x6c5babacd294a51a4598ae519161937e5e8455e288692829c40e3d16c1eb20f914a50956819ba2b
  | 7, 98 => 0x25ec2acec54dc1bb8ede25e5d07a1616ee1ae45403ae31eeee290a5a36258dc5613aa2282118b4a4
  | 7, 99 => 0x858a086c0eba6543c01e1381e690fb51ebf89a2c25aa325e7f2195e14ad8a887b37d6a1881eaaa73
  | 7, 100 => 0x40c97079470dd7786c1b89c378444f07aea90c7b960f818837a2241965371c0629ed374dc5603872
  | 7, 101 => 0x86e3d1dec73ee183c074b3a769c0fb8f67713d370dc1e9915725c623241a25ed790cc36863da186e
  | 7, 102 => 0x2dc975dd3725e2755e6f1ddac8466f9464db7ef3861fa55c371ec1e4c0df8b6a938e7ba10084de40
  | 7, 103 => 0x19c971823437e6350469078a59064aaaa16212e440c65188678584f5aa2b86ac932497b568007862
  | 7, 104 => 0x1b8f0af0620dd3716e5125c565a8628c2ca195370205625c1a21c7425a182dd4307ae187d41a001e
  | 7, 105 => 0x29437
  | 8, 0 => 0xbe2f9188f019437942f59c62ca06f886e6b1881e18af7bd897bd6ef194620dcf0a3a6ebd2e68ec1e
  | 8, 1 => 0x942fd25eec942f818a24bf2acbe6efa3862992e6bd81ebd6fb4de6b13a81be862bd68e0dc65ab23b
  | 8, 2 => 0x9ac1ebb01eab15e18865ba22cba15ea06a9bea1f8ee3b196ef25efebee2c3c2ac19462bee1b90ae8
  | 8, 3 => 0xba0658cc1e0de6bbd66490aacbe250962fb07a8e0de8eb9a7190af9bfe81aa650196f58be8ebd624
  | 8, 4 => 0xaa4370def8a06f4846fdbe63b8be810de8194300bd6589922407a6bbe2a9bf6e8a06fcbe2813c037
  | 8, 5 => 0x942fbbd301aa66b87e3bbdef818aef18ae618ae8bf41ea04629401ebec65c02f7194f09421bb9afb
  | 8, 6 => 0x942fb8b224a3af59ba42bbe6b196febec62be6f407a81bf23bbd462194979ac378b01e8cefb57afc
  | 8, 7 => 0xa3aef07a11aa671c08623c13707837bb22cbd6fb06ee89aefe07a42bdc1ebe62c96037bf0629401e
  | 8, 8 => 0xbf6ff18afeab01e07a119c41e1881e57937aa6fca0642c06819ba6b992f407af5c0437bf6f4bd6e8
  | 8, 9 => 0xbf0973c28ebb2ac9c465bd862bfe500dc62bf68e992f5196818ed370dc62a07011881ebe862bdc1e
  | 8, 10 => 0x7afdbdc37bdaf88ce6b0dc37bea8e18afdbea3b8cc1e18865ab0f08ec1bbd70007af43c2fb8ee50
  | 8, 11 => 0xa3a3b9423b8904e07afcc0702c02e6bea50a062fc0671c0a33bdd379aef5bd2508eefbbe224bff01
  | 8, 12 => 0xbda8ebd4658eef59ae2413a6b9c68ebf650a041e90a3b8ce6e07a6bc02fd0def6bf2e6c06fd07afe
  | 8, 13 => 0xbd81e87e1b99271be93794301bd6248ce8e9426b9c63bbd6fbbde50bee71bdb0194065bea81be41e
  | 8, 14 => 0x7a8ebb224be63baa49718aa98cc1ebf6f89ae24bee50bee6b1883718afab9a2c18aac942e80def9
  | 8, 15 => 0xdeff8b03718a2f06c6557aa9bb250ab224940f0bbe5825eac18afdbf037bda3318ae8bea500de6e
  | 8, 16 => 0x1881e9ac1ebf6ec90a1107a2cbf2f81884e8cc1e5781e13a6ba3a64bb2ef89062194373c065be837
  | 8, 17 => 0x86c1ea046290afd0de50bdc1eb9af80786518a8e0df00a3a3b25e8e18a81bd81ea06ac0dc6218a33
  | 8, 18 => 0x25efbbd6efa066bbf301bea50bbe1f4dc37bb2f718afd07afb18ae618a81bf700bb062bbe428b01e
  | 8, 19 => 0xb9af7ba3018eef5bfa2c0de8e962fdbd302ab23b4defcbbefbba242c02f513a2cbe68ebf86218a2c
  | 8, 20 => 0x9ae11a063bbea7190aec99062bd2efbd63ba3a50a06ec196efaa70107aec90af6bee7190a8ea3862
  | 8, 21 => 0xa06fb18af60795e90afb940655795e0de8e9ba3b18a8ebe624bda8ebf681078f0bf55ebd6fda3b00
  | 8, 22 => 0xc026bbd23318a819923b4deefaa6fa892f9bda1f57a5007af4ba23bbea5057a3b188650def9bf664
  | 8, 23 => 0x8cc1ebd0f0b981ebeefd9ae3b196fe3c300ab22f25c65bde6b07afdbd0370dea918a248ee339aefe
  | 8, 24 => 0x6c1ec046207afebd0370795e0de81c023bb981eab2fcbda6bbfefbc0b01a3a714dc62
  | 9, 0 => 0x15e5795e57862578f0578f0188f0578f03c15e3c0f01895e3c0f0578f03c0f03c062
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 3 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 4 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 5 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 6 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 7 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 8 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 9 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 10 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 11 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 12 => checkCutEntry dom_57 roots_57 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 23 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 23 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5 : ∀ i, 0 ≤ i → i < 176 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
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
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1109 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 1104 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1109 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256))))) (range_split (range_split (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400)))) (range_split (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464)) (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544)))))) (range_split (range_split (range_split (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)) (range_split (range_split z6_624 z6_640) (range_split z6_656 z6_672))) (range_split (range_split (range_split z6_688 z6_704) (range_split z6_720 z6_736)) (range_split (range_split z6_752 z6_768) (range_split z6_784 (range_split z6_800 z6_816))))) (range_split (range_split (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880)) (range_split (range_split z6_896 z6_912) (range_split z6_928 (range_split z6_944 z6_960)))) (range_split (range_split (range_split z6_976 z6_992) (range_split z6_1008 z6_1024)) (range_split (range_split z6_1040 z6_1056) (range_split z6_1072 (range_split z6_1088 z6_1104)))))))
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
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1054 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 1040 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1054 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512)))))) (range_split (range_split (range_split (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576)) (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640))) (range_split (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)))) (range_split (range_split (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832)) (range_split (range_split z7_848 z7_864) (range_split z7_880 z7_896))) (range_split (range_split (range_split z7_912 z7_928) (range_split z7_944 z7_960)) (range_split (range_split z7_976 z7_992) (range_split z7_1008 (range_split z7_1024 z7_1040)))))))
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
private theorem z8_208 : ∀ i, 208 ≤ i → i < 222 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 208 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 222 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 20 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 4 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 20 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (18432110741602243359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128255__k11_aux

theorem PEqualNP.Outside.V_meta_128255__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432110741602243359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432110741602243359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128255__k11_aux.upper, PEqualNP.Outside.V_meta_128255__k11_aux.lower⟩
