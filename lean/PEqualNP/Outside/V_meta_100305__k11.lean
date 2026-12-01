import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100305__k11_aux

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

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xffeeccccffeeccccff008000ff008000ffeeccccffeeccccff008000ff008000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfefefefeccccccccf0f0f0f080008000fefefefeccccccccf0f0f0f080008000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffefefeffeeccccfff0f0f0ff008000fffefefeffeeccccfff0f0f0ff008000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_95
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (6, 70), (7, 15), (7, 71), (8, 24), (9, 25), (10, 26), (10, 74), (11, 15), (11, 27), (11, 75), (12, 28), (13, 15), (13, 29), (14, 15), (14, 30), (14, 78), (16, 24), (17, 25), (17, 81), (18, 26), (18, 82), (19, 27), (19, 83), (20, 28), (21, 29), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (64, 66), (65, 67), (65, 81), (68, 70), (69, 71), (69, 85), (72, 74), (72, 88), (73, 75), (73, 89), (76, 78), (76, 92), (77, 79), (77, 93), (80, 81), (80, 82), (80, 88), (84, 85), (84, 86), (84, 92)]
def r1sG : List Nat := [2, 3, 6, 7, 7, 8, 9, 10, 10, 11, 11, 11, 12, 13, 13, 14, 14, 14, 16, 17, 17, 18, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 64, 65, 65, 68, 69, 69, 72, 72, 73, 73, 76, 76, 77, 77, 80, 80, 80, 84, 84, 84]
def r2sG : List Nat := [66, 67, 70, 15, 71, 24, 25, 26, 74, 15, 27, 75, 28, 15, 29, 15, 30, 78, 24, 25, 81, 26, 82, 27, 83, 28, 29, 85, 30, 86, 31, 87, 66, 67, 81, 70, 71, 85, 74, 88, 75, 89, 78, 92, 79, 93, 81, 82, 88, 85, 86, 92]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [84761368467537, 84762593204239, 15725289882127, 15493361637391, 80346142087249]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 2
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe5a07a4a040506a8
  | 6, 0 => 0xdc0183aa981c673a8d68804286c03ac183d52acc755dd77071b7a4442045feb6
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0fcccccccc00000000ccccccccaaaaaaaa00000000a0a0a0a0ffff000000000000ffff0000ff00ff0000000000ff00ff00cccccccc00000000c0c0c0c0aaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | 0, 1 => 0x555555550000000055555555f000f00000000000f000f000a0a0a0a000000000a0a0a0a00000000000000000fffffffff0f0f0f000000000f0f0f0f000ff00ff0000000000ff00ffffffffff00000000f0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x436505432105
  | 6, 0, 0 => 0x43a610643a6e0643d61064361c06b43a6164a6190643861064361706
  | 7, 0, 0 => 0x43a6106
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
  | 0, 0 => 0x1c3c701fc0fe300000f1e38f9f03336cc006018fc000fffc000003fc00003ffe000000f003801c03336cd986e5afffff00000000
  | 0, 1 => 0xfccc9326791a503c000003f00003030cc00601800000ffffffffe3c38fe03f01cfc03ffffc001fffffffe03f01c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1c3c701fc0de34955bf1e3af9f27336cd10ea1afeaa4fffd54e093fc056afffe84955bf143ab1f27336cd98ee5afffffa9520917
  | 0, 1 => 0xd8cc9326711a583c005603f20823030cc00e2180000056adf6e8e3c38fe03f21c6c03fa9500017fffffff53fb1f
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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

def isoMv_111 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_111 : Lower dom_111 roots_111 goal_111 8 :=
  lower_iso isoMv_111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95

namespace S_127
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (4, 36), (5, 37), (6, 38), (6, 70), (7, 15), (7, 39), (7, 71), (8, 24), (9, 25), (10, 26), (10, 74), (11, 15), (11, 27), (11, 75), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (14, 15), (14, 30), (14, 46), (14, 78), (16, 24), (17, 25), (17, 81), (18, 26), (18, 82), (19, 27), (19, 83), (20, 28), (20, 52), (21, 29), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (32, 36), (33, 37), (33, 97), (34, 38), (34, 98), (35, 39), (35, 99), (40, 44), (40, 56), (41, 45), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (48, 52), (48, 56), (49, 53), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (64, 66), (65, 67), (65, 81), (65, 97), (68, 70), (68, 100), (69, 71), (69, 85), (69, 101), (72, 74), (72, 88), (73, 75), (73, 89), (73, 105), (76, 78), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (80, 81), (80, 82), (80, 88), (84, 85), (84, 86), (84, 92), (84, 116), (96, 97), (96, 98), (96, 100), (104, 105), (104, 106), (104, 108), (104, 120), (112, 113), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [2, 3, 4, 5, 6, 6, 7, 7, 7, 8, 9, 10, 10, 11, 11, 11, 12, 12, 13, 13, 13, 14, 14, 14, 14, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 32, 33, 33, 34, 34, 35, 35, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 48, 48, 49, 49, 49, 50, 50, 50, 51, 51, 51, 64, 65, 65, 65, 68, 68, 69, 69, 69, 72, 72, 73, 73, 73, 76, 76, 76, 77, 77, 77, 80, 80, 80, 84, 84, 84, 84, 96, 96, 96, 104, 104, 104, 104, 112, 112, 112, 112]
def r2sG : List Nat := [66, 67, 36, 37, 38, 70, 15, 39, 71, 24, 25, 26, 74, 15, 27, 75, 28, 44, 15, 29, 45, 15, 30, 46, 78, 24, 25, 81, 26, 82, 27, 83, 28, 52, 29, 53, 85, 30, 54, 86, 31, 55, 87, 36, 37, 97, 38, 98, 39, 99, 44, 56, 45, 57, 105, 46, 58, 106, 47, 59, 107, 52, 56, 53, 57, 113, 54, 58, 114, 55, 59, 115, 66, 67, 81, 97, 70, 100, 71, 85, 101, 74, 88, 75, 89, 105, 78, 92, 108, 79, 93, 109, 81, 82, 88, 85, 86, 92, 116, 97, 98, 100, 105, 106, 108, 120, 113, 114, 116, 120]
def mpG : Nat := 0x3fffffffffffffffffffffffffff
def pool6G : List Nat := [47378642311439, 92691440408657, 84847318148193, 84762593204239, 84848828097551, 75965326301265, 92457996862033, 114681336374369, 123459070794833, 75957222906449, 75965814880337, 92655565346897, 71688025413713, 76085735859297, 15725626475023]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 2
  | 6 => 48
  | 7 => 348
  | 8 => 416
  | 9 => 30
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa8f45f6d0c1ef81a
  | 6, 0 => 0xe9fe5642e90c3f27e7bab1f1e6c9c847e4431f5cda524c86d71d5b42cc6e83b4c8fe9ef7c067cfb8c001035dbeb09457be74452db96108cfb7475a27b2bee02fb1c02771b09b4353a03cb75c9e36307d9c4d230195e6e68c93c73c0e907e80cf8b72df238b4d085f7c8810d36f6fa57e6a04381565f0e2da5c80e2015a2dd8fd591270ca4ca5cd304c64e8774a722e7141f6b18e3b519c1d31a860362c0753bf2a009c0328f126a7275e69d922021b03198355c2133958aa03eb20ac025458cc
  | 7, 0 => 0x1b68deb61ae869901abab8251aa044c119a3723618734bb317f3691517f2add517bf34b416e0664516d9da461677a176166030cc15bdb967146ac20b13a9910b130cb9c812378f8012373fbc12344f221217d21811a581a210ffd7920facef040f8507840f3ad1d20eb4685e0e150fb00d69f8b30c629d610c51f0e90c110c300b26d09a0af0cca80a6e173a0a35e04f0a1027590975d7d209380fd4091f35f40891d3ec086f3aa907c4f17b0778739c072f7f9a06eb86ba06702c4b0650a42c061fa530060a6a3f05d95f520508f76c04c0302b04bc78390488472a0401179903d1490502d6b5970285c8da012a99ce0127e61400fc454700e3454100ddacaa
  | 7, 1 => 0x3aa9afbf39529d45393e2975390fc92637754f5e36b60ac036ae235835a6f5cd3535c0653493d50e341521d832f7a62632a63d72328181fc3263c0e530f6cd0c30ea050630c187482fa77c282f2ce4cc2ea2529b2e2d98992e26603a2e17c79a2df7d7e62dc2dfc42d81fb0b2d3c4e342ba14e5f2b6264c42b57f9062b2ee6b12a95d5372a52b62929fdf00929689b0729118cb728f126a728e7344628727a44276fbca3274327e3265d7657254d36b024ee0a3e24e08d72249ed59223f4142323daaaca228d49a2227764612190ddfa20d44a152086e9f02014f6c61f951b0b1e4bb9171cf51ab41cbc460c1c2ddfdb1c1b4f211be5404a1be51b771bd7173a
  | 7, 2 => 0x5f5746985ef28c9d5e0501665d81b6995c8581a55bf3cfaa5bc1c96e5bb265c85b5bdba75b4b4ee95b309a2b5a659f515a25d2055a0910cb59df749a59cbb91358e63e3958d65031577cac46566cd1dc55a403045560122954ff3522531b31dc52bede43508cb812501468924f9b58fd4e924c5f4ddd2f934cdeec904ca5cd304b96cca04b49022a4a77870c4982a83a48eba98648d1af4748a7e7ea48471d1645eb763a45cebaee44e74dc1446036eb434e2aa44325822442e5da0542b626ee428bfec142610e84421dfd1940f555e23e466f023e43a00d3e06d4c33d306db33d0d0d823cabcc2d3c5a87423c1464d73c0b48e53bdd40a63b6da7023b4aeb91
  | 7, 3 => 0x8f0439188ec3545f8e112fb38da15e9c8cc4c84d8c384a3689a81592898c180c88dc4f82868e905286815118862eae2a83d55b4e8323c83582bdd06b8224bef181cfd0f98159c9f0803e2e717f16c98d7e36f1407d6d98b07c14b8b77b917a6e7b694c667b09463f78975718774e850776ba1dcf75a90ab17431651f73b364657168e670708c04e0706e71056fea429c6fc74e8e6f0d31046da735336cf2dada6bb7cb9c6bb74b316b47c2456b12ba756af397156a775071698594816937a9b768bb24ff683716da682b067e67a26e0d6615b50d66028f3c653b971b64e4a61b64b2fce3640b0b21639ff5ea62ccf2c46200f11860b4ef9f601628c45fe8db15
  | 7, 4 => 0xdb640746d721fc4ad5cd7a0bd4aeeb49d008803ece48aed4cdd53e1bcd679067cd3d5fe9ccfc7b30cb214f4fc945605bc69f804ec4a68e92c3246cf4c31dbbbfc1ef4465c18604b2c0666588bc57628bb951b987b89a4bd5b7abe818b7599c14b739b4d9b6b87180b5f12616b5c72fceb5a4d64fb398956eb3615525b357b0b5b288bb04b25f9167b096b845afa095e0ae322b3fac52b293aac1d3c5aaaa1b96aa2adcf2a9f4ce58a890d603a7d3d57ba74ba7daa5b70c88a506fc81a450281ba1c4a359a17419bfa13bc272a11191f4a0d0ad3b9f15fc5a9ef5815a9ebf4db09d94ea5e9d693aad9d1992669bab27c5979656a2973c8cc792bf51af8ff1716e
  | 7, 5 => 0xfa66c5d8fa61d661f860be5ef778a92bf72cb833f3e928d1f1910b3ef0c94cbfefb97255ee28c7bfecb0f16cec34e7f2ebf8487bea43a18ae825346ae7dad2e7e7bab1f1e0943642e04c7110e01c9ac7df62b702debbf3e3debad3e1ddac1979dd8dea65dcc2863adbef145fdb89aee9
  | 8, 0 => 0x15d5932115c9f8f41526407d14e4c63813e03d4013b9b29913753dcd13172ba7127e08431203cd3d12034bf411f56dd811f2fca411aa665d11a74fbc1134d98b10cf47f7100673930fd78a7a0fccaf800fc3b1df0f3fa5900f3ad1d20ebf39420e0eabe20dd52f760dcb36fc0d82bce40c5d09e50c51f0e90bfe0a830a7b81a90a6e173a0a39349c0a1fa6d609de22d109d68ccf08f35af20833f08107db97c807c4f17b078c2302074f616d072f7f9a069910f8068a022606313f6305dedabf053879fc04dcbd2404d9263804c063540449746d03b7b6530335e21d02c61e3b02aad2c5029f3d03011ae94c00e490f200e34df100ddf2a300cfb35b00274461
  | 8, 1 => 0x32f7a62631caa44b316461b030ef0df92efa42272ee480802ecb0af82ecb07db2eaf12402e5ad0f42e4d59812de250752dc2dfc42dbc729b2d9c2f0a2badc3472b7606152b61d0852adb030f2a4383fa29bd37e2298a64c928e43b1e27700177263c19f42629e4ba2617efd525050bbd24ebbc0224582c8423c8f7f12337f35b22a83ace224ab559213adaef20d53b2f20d44a15209f67771f598dcd1f233dd11dedaf2f1d6cc1251d29cf891cf51ab41cca14431cb620801c4f9d401c429a3b1b7a5e6c1b2c93f61b23c1681a8a871e1a69146e19adf713194af0fa19056fde18f6971718d249fc18734bb317beeb92179e92531795e897166637bb15ecdf7b
  | 8, 2 => 0x4b68370a4a3e12424999d4f84982a83a47aa86504747e7a84732c7a14719203d46710d20466ebc01465f8381460f73274553225e455186bb454ab35b44e8ce4a44bce07c4328eb0143007ac44210a9cf416b83fa41063c8740fbaa5140c7e70740bb7374404f1c0b3f6bf1183f2081f13ef803273edf9d383ea9d6383e95daab3e8e344a3e70b6583d6e44253d5b38783d4653de3d421e443cecc7523c82caf53c5a87423c1a0eb13bef7fd43ac240543ab903833a93fdb63a5d6d8d3958a0f338e1339038b59803379bce51375cae673758d8c13674907336703f8936650291360eea82360b263135758c3a353ad8eb351f28e734fa3e95343d60ba340a2dc3
  | 8, 3 => 0x6fe72bac6fe334a96efb5b9c6e99fac66ddf391b6db13d6a6ce1db266c3fb0cc6c2af9786bdfc9916a43e066698745fb686b79bd67fd978d670c27f965a3f96a658d4dec6589e6d0657e3cb1653f8376650d0185640b0b21639ff5ea63794d07632cf8986256236e61ea5a3f61c4ca0961aab76f611f4c9560de9ed75fe8db155f0070025ec4e5225dfdfb1f5df314645cf92bd15c4f4d0e5b5f44915b104e755ab1743c5a659f515a3189ca58afec95586cdc5d57071c3856bc14ea5648323b55cccda355ca6f1f547a381d53064a7252f4ce4052c743405169f3c250a5f51e4fd860234f47666b4f3dc68f4f23b3f54ef8d9b44ea4dd984ddd2f934ca88dbe
  | 8, 4 => 0x96d0746a95f6170295beaa3695a5e402936e5d7d92e93b1e92e0a5cc92b76c1d925af4c5913ca0a890bdf752904481bd8f0439188ed83cbc8cf9d90f8a59084f8a31c0758836d17687d44ae6878bfb77873e452386ca8c49869920c38679d8ee84554d618379858d82bdd06b82b4986e82912c538245fc6c81825f1680bf2f298059a2527f3218677f07cb617eb1fcf27e66cd0b7e439ce07e29b6107df89e587d7af2fe7cd1c3137c5139427b6994847b4f81ea7b34b1e67a915ed17a72d59579eac4a4796de2c7789c2ad6775fe21d7656ba3b756a51b37546e97a74c2d76b748f851c7433b9e773f5bfea73f2d574739aba4d736600f47168e6706ffad12e
  | 8, 5 => 0xcb9ed109cacc134fcaada87dcaa8a944c88e04d1c807aeddc5abd254c4fea445c4c3a943c23db30dc1c961a3c1a17268c01f313fbf932072bf203be4beaa9bedbe91cc00be46a967be137c31bdadf2e6bd803bb0bd29a123ba193071b917cd8fb8d96746b6b87180b5f3d32ab398956eb2f317fab2eae545b288bb04b1c03c6dafb0ccd5ad3efc7bac857047ac0707d9ab623f55ab44df69ab2c30bbaaaa1b96a87d0737a854886da8249728a641cd3da54897d8a3a5a005a390573ea22ad984a1227608a11191f4a02f27bea01ea3699fdffdca9e7fde839e3da5289d88b8ae9c2db8489b2729919980045f98a02c33988a940b9856c76d980b9786971b78fa
  | 8, 6 => 0xfb443382f50052a3f4d53b27f4062968f3b5d1abf11ca230f0ca0198f0c94cbff023cf4bef602a22ea6b2033e955a311e5439b84dffc3c88df995cf2deea97d0de43756add836026dd2676c2dcdb46dbdc73032bd980a4dad8a058a1d5785759d4e71ac7d2ef6187d292fa8ed0cad57ccd75390ecd3d5fe9cd087d4bcbf8a2e1
  | 9, 0 => 0xd292fa8ecd3d5fe9cd087d4bc56e85b2be137c31b398956eb2f317faa11191f4904481bd7be7163e63e0daa35c4f4d0e586cdc5d4328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b2efa42272eaf12402a92cbe415d5932113753dcd120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffaaffaaffaaffaaff00ff00ff00ff00fafafafafafafafaf0f0f0f0f0f0f0f0cccccccccccccccc8888888888888888ffffffff00000000ffffffff00000000ffffccccffffccccffff0000ffff0000ffccffccffccffccff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaa8888888888888888
  | 0, 1 => 0xff00ff00ff00ff00ff00ff00ff00ff0cc33cc33cc33cc33cc33cc33cc33cc33aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000ff00ff00ff00ff00ff00ff00ff00ff00aaaa8888aaaa8888aaaa8888aaaa8888eeeeeeeeeeeeeeee0000000000000000ffff0000ffff0000ffff0000ffff0000
  | 0, 2 => 0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffaaaaaaffaaaaaaff00aa00ff00aa008888888888888888888888888888888855aa55aa55aa55aa55aa55aa55aa55aaffff8888ffff8888ffff8888ffff888800000000ffffffff00000000ffffffffcccccccccccccccc0000000000000000cccccccccccccccccccccccccccccccc
  | 0, 3 => 0xffffffffffffffffcccccccccccccccccccccccc88888888cccccccc88888888fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0f00ff00ff00ff00ff00ff00ff00ff00f00ff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ffaaaaaaaaaaaaaaaa00000000000000001111111111111111ffffffffffffffff
  | 0, 4 => 0xfafafafa00000000f0f0f0f000000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a03c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3caaaaaaaaaaaaaaaa5555555555555555ff00aa00ff00aa00ff00aa00ff00aa003333333333333333ffffffffffffffff77777777777777777777777777777777ffffffffccccccccffffffff00000000
  | 0, 5 => 0x66666666666666666666666666666666ff00ff00ff00ff0000ff00ff00ff00ffffccccccffccccccff00cc00ff00cc00fafafafa00000000fafafafa00000000cccccccccccccccc333333333333333333333333333333337777777777777777eeeeeeeeeeeeeeeeaa00aa00aa00aa000000ffff0000ffff0000ffff0000ffff
  | 0, 6 => 0x5555555555555555aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee8888888888888888aaaaaaaaaaaaaaaa8080808080808080cccccccccccccccc8800880088008800ffffffffffffffffaaaaaaaaaaaaaaaa3333333333333333cccccccccccccccc999999999999999999999999999999995555555555555555ffffffffffffffff
  | 0, 7 => 0xffaaffaaffaaffaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaaa00aa00aa00aa00fffffffffffffffff0f0f0f0f0f0f0f033333333333333333333333333333333f0f0f0f0f0f0f0f00000000000000000aaaaaaaaaaaa8888aaaaaaaaaaaa8888fefefefefefefefef0f0f0f0f0f0f0f055555555555555557777777777777777
  | 0, 8 => 0xccccccccccccccccc0c0c0c0c0c0c0c00000000000000000ffffffffffffffffffffffff00000000f0f0f0f000000000ffffffffffffffffff00ff00ff00ff000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff00ff00ff000000000000000000cccccccccccccccccccccc00cccccc00000000003333333300000000ffffffff
  | 0, 9 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeedddddddddddddddddddddddddddddddd4444444444444444444444444444444433333333333333332222222222222222333333333333333333ff33ff33ff33ffaaaaaaaaaaaaaaaaaaaa8888aaaa8888fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 0, 10 => 0xff00f000ff00f000ff00f000ff00f000f0f0f0f0f0f0f000f0f0f0f0f0f0f000fcf0fcf0fcf0fcf0f0f0f0f0f0f0f0f0ffffffff88888888ffffffff88888888eeeeeeeeeeeeeeeeeeeeaaaaeeeeaaaaffff0000ffff0000ff000000ff000000fff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000
  | 0, 11 => 0xaaaaaaaaaaaaaa00aaaaaaaaaaaaaa00ccffccffccffccff00ff00ff00ff00ff0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0f0f0f0f0fffffffffffffffffffffccccffffccccffffccccffffccccafafafafafafafaf0f0f0f0f0f0f0f0f55555555555555555555555555555555ffffffffffff0000ffffffffffff0000
  | 0, 12 => 0xcccccccccccccccccccc8888cccc8888ffffffffffffffffa0a0a0a0a0a0a0a0f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222aa00aa00aa00aa00aa00aa00aa00aa00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 0, 13 => 0xff00cc00ff00cc00ff00cc00ff00cc00ffffffffc0c0c0c0ffffffff0000000000ff0fff00ff0fff00ff0fff00ff0ffff8f8f8f8f8f8f8f8f0f0f0f0f0f0f0f0cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cff00ff0fff00ff0fff00ff0fff00ff0faaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
  | 0, 14 => 0x555555555555555555ff55ff55ff55ffa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ff00ff00ff00ff00ff00cc00ff00cc00cccccccccccccccccc00cc00cc00cc00ffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00fcfcfcfcfcfcfcfc0000000000000000ffaa0000ffaa0000ffaa0000ffaa0000
  | 0, 15 => 0xf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f005050505050505050505050505050505ffffffffffffffffc0c0c0c0c0c0c0c0f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0
  | 1, 0 => 0x11111111111111111111111111111111ccccccccccccccccccc0ccc0ccc0ccc033ff33ff33ff33ff33ff33ff33ff33ffaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaffffffff0c0c0c0cffffffff0c0c0c0cdddddddddddddddd5555555555555555eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa
  | 1, 1 => 0x30303030303030303030303030303030fafafafafafafafafafafafafafafafaffffffffffffffff1111111111111111ffffffffffffffffa000a000a000a000f0f0f0f080808080f0f0f0f080808080000000000000000000ff00ff00ff00ff333333333333333330303030303030303300330033003300ff00ff00ff00ff00
  | 1, 2 => 0x3030303030303030303030303030303ff00fa00ff00fa00ff00fa00ff00fa00ffffffffffffffffffff0000ffff0000ffffccccffffcccc00000000000000000000ffaa0000ffaa0000ffaa0000ffaa5500550055005500ff00ff00ff00ff0055555555555555555500550055005500f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3
  | 1, 3 => 0xffaaffaaffaaffaa0000000000000000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffffffffff555555555555555555555555555555550000000000000000fefefefefefefefe0000000000000000ccccccccccccccccc8c8c8c8c8c8c8c8aa22aa22aa22aa22aa22aa22aa22aa2200ff00f000ff00f000ff00f000ff00f0
  | 1, 4 => 0xfaaafaaafaaafaaaaaaaaaaaaaaaaaaaf0f0f0f0a000a000f0f0f0f0a000a000f0f0f0f0c000c000f0f0f0f0c000c00000000000000000005555555555555555ffffffffccccccccffffffffcccccccccccccccccccccccccccccccc00000000eeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 1, 5 => 0x55005500550055005500550055005500aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0ffffffffeeeeeeee00000000000000000fff0fff0fff0fff0fff0fff0fff0fffffff0055ffff0055ffff0055ffff00550000000000000000333333333333333305050505050505050f0f0f0f0f0f0f0fffffaaaaffffaaaaffffaaaaffffaaaa
  | 1, 6 => 0xff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccccffccffccffccfff0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3eeeeeeeeeeeeaaaaeeeeeeeeeeeeaaaaffffffffff00ff00ffffffffff00ff00ff00ff00ff000000ff00ff00ff00000055555555555555554444444444444444ff55ff55ff55ff55ff55ff55ff55ff55
  | 1, 7 => 0xffa0ffa0ffa0ffa0ff00ff00ff00ff00f0f0f0f000000000f0f0f0f0f0f0f0f01111111111111111555555555555555500ff00aa00ff00aa00ff00aa00ff00aa0000ffff0000ffff0000ff000000ff00eeeeeeeeeeeeeeeeccccccccccccccccff00ff00ff00ff00ff00aa00ff00aa00ffffffff88008800ffffffff88008800
  | 1, 8 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cf0f0f0f0f0f0f0f0f0f0f0f000000000afafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a03030303030303030f0f0f0f0f0f0f0fcccccccccccccccccccccccccc00cc00f0f0f0f0f0f0f0f0f0f0f0f0f000f000ffff8888ffff8888ffff0000ffff0000
  | 1, 9 => 0x55ff55ff55ff55ff55ff55ff55ff55ffccccccccccccccccc000c000c000c000ff330000ff330000ff330000ff330000aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0aaaaaaaaaaaaaaaaa000a000a000a000ff00fc00ff00fc00ff00fc00ff00fc00aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00ffff0000ffff0000ffff00ffffff00ff
  | 1, 10 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb000f000f000f000f000f000f000f000fffffffffcc00cc00ffffffff00000000aaaaaaaaaaaaaaaaaa88aa88aa88aa88ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ccccccccccccccccddddddddddddddddffffffffffffffff8888888888888888
  | 1, 11 => 0xeeeeeeeeeeeeeeeeffffffffffffcccc0000000000000000faaafaaafaaafaaaf000f000f000f0000f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5fccccccccccccccccffffffffffffffff0000000000000000cccccccccccccccceeeeeeeeeeeecccceeeeeeeeeeeeccccff00ff00ff00aa00ff00ff00ff00aa00
  | 1, 12 => 0xffffffffaaaaaaaa000000000000000000003333000033330000333300003333a000a000a000a000a000a000a000a00000aa00aa00aa00aa00aa00aa00aa00aaffffaa00ffffaa00ffffaa00ffffaa002222222222222222aaaaaaaaaaaaaaaaffffffffffffffff333333333333333333333333333333330000000000000000
  | 1, 13 => 0xfffcfffcfffcfffcfffcfffcfffcfffcfcccfcccfcccfcccfcccfcccfcccfccce0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ff33ff33ff33ff33ff33ff33ff33ff33f0f0f0f0f0f0f0f0f000f000f000f000eecceecceecceecceecceecceecceeccf0f0f0f0f0f0f0f0f0f00000f0f00000ccccc0c0ccccc0c0ccccc0c0ccccc0c0
  | 1, 14 => 0xffccffccffccffcc0000000000000000000000000f0f0f0f000000000f0f0f0fffffffffffffffffffffffff00000000ffffffccffffffccffffffccffffffcc00000000000000000000ffff0000ffffffffffffeeeeeeeeffffffffeeeeeeee3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f88888888888888880000000000000000
  | 1, 15 => 0xffffffff0f0f0f0fffffffff0f0f0f0ffaaafaaafaaafaaafaaafaaafaaafaaaf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8fffff0f0fffff0f0fffff0f0fffff0f000000000555555550000000055555555ffffffffffff00000000000000000000ccccccccc0c0c0c0ccccccccc0c0c0c05f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f
  | 2, 0 => 0xffffffffffffffffeeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0fffff000fffff000fffff000fffff000aaaaaaaa88888888aaaaaaaa88888888ffff3333ffff3333ffff3333ffff3333f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00000000000000000ff00ff00ff00ff00
  | 2, 1 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8fffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000fffffffffffffffff5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5ffffffaaffffffaaffffffaaffffffaaffff0000ffff0000ffffffffffffffffffffffffffffffffffffaaaaffffaaaa
  | 2, 2 => 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc00f000f000f000f000f000f000f000f00ffeeffeeffeeffeeffeeffeeffeeffeef0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ff00ff00ff00ff00aa00aa00aa00aa0000000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0fa0a0a0a0a0a0a0a00000000000000000
  | 2, 3 => 0xf0f0f000f0f0f000f0f0f000f0f0f000aaaaaaaaaaaaaaaaaaaa0000aaaa0000f000f000f000f0000000000000000000ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0cccccccccccccccccccc0000cccc0000
  | 2, 4 => 0xffffffffff00ff000000000000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0000000000000ffff000000000000ffffcc88cc88cc88cc88cc88cc88cc88cc88ffffffffaa00aa00ffffffffaa00aa00fffffffffffffffffafafafafafafafa
  | 2, 5 => 0xffffffffff00ff00ffffffff000000000f0f0f0f0f0f0f0f0000000000000000ffff0f0fffff0f0fffff0f0fffff0f0ff0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffff00ffffff00ffffff00ffffff00ffffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaa00ff00ff00ff00ffffffffffffffffff
  | 2, 6 => 0xfffffffffffffffffcfcfcfcfcfcfcfcffffff00ffffff00ffffff00ffffff00ffffffffffaaffaaffffffffffaaffaaffffff00ffffff000000000000000000ffff5555ffff5555ffff5555ffff5555cccc8888cccc8888cccc8888cccc8888ffffffffaaaaaaaaffffffff00000000f0f0f0f0f0f00000f0f0f0f0f0f00000
  | 2, 7 => 0xffffffff00ff00ffffffffff00ff00ffcccccccccccc0000cccccccccccc0000ffccffccffccffcccccccccccccccccc80808080808080808080808080808080ffffff00ffffff00ffff0000ffff0000ffffffffcc00cc00ffffffffcc00cc0000cc00cc00cc00cc00cc00cc00cc00ccffffffffffffffffffffccccffffcccc
  | 2, 8 => 0xc000c000c000c000c000c000c000c000ffffffffffffffffaa00aa00aa00aa00fafafafafafafafaaaaaaaaaaaaaaaaa33003300330033003300330033003300fa00fa00fa00fa00fa00fa00fa00fa00fff0fff0fff0fff00000000000000000ffffffff33333333ffffffff33333333ffffffffffffff00ffffffffffffff00
  | 2, 9 => 0xfffafffafffafffafffafffafffafffafffffffffffffffff000f000f000f000faf0faf0faf0faf0faf0faf0faf0faf0fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000cc00cc00cc00cc000000000000000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffffcc00ffffcc00ffffcc00ffffcc00
  | 2, 10 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x808038180aa040180802005
  | 6, 0, 0 => 0x10101c0803418c0002020160100045800040182c020008b00008080d804200d600010100b0081412c000202002050d065800180202016010ab0000808058402e0c60001010160084018c000202016010a8258000404004201406300008130402c020960002016010004822c0002020200d0783180004040041c0d06300008080580414096
  | 6, 0, 1 => 0x10100b0083456c00020201601150658000404004001a08b010100b00840520970001010070081432c000202c020514065800080589c20260630000808058344a0c600010100b0084048c000202046010802580004040042a1a04b00044040402c0200600010100b0088412c0010020161d0f835800040402c021e04b00008080587400116
  | 6, 0, 2 => 0x10100b1c85412c000202016011c045800040402c02050cb0000808058042037600010100b008d822c000202016011a84580004058042a2804b000080805804681960001010070304066c0002020160119035800040402c023106300060040402c0205600010100b008bc18c00020200210068b980004040b4020d063000100b160404c0c6
  | 7, 0, 0 => 0x10100106814340c700010100b00934980c700010100b00834960c700010100b00834940c7000801002008401a0c700010100b00840920c700010100b2411c1a0c700010100b008340011700118100b00914200d7000101044080348642700010100b009041a0c700010100b008400a19700020160108034800c700010103f008407c0c700010100b1e834783b700010100b00840740c7
  | 7, 0, 1 => 0x10b608058041a09700010100b08034b40c7001180808058042059700010160d1e10c500c7001600857008401a0c700010100b2b0401a0c700020160127054240c700010100b2a8401a0c70001088010803450427001500808058049c0c700010100b008406619700010100b0094c200c7000101001068f0340c700010165208034860c700010105128034780c700010100b27938200c7
  | 7, 0, 2 => 0x10100700840c20c700080100b08034860c700010164830034500c700010100b00840be0c700010105700840b20c700010164f08034500c700118100b16004200d700010100b008001811700010100108034bc0c700010100b008404c0c700010100b08034ba0c700010200d21868500c7001700808058f4200d70001010020e8401a0c700010100b08034860c700010060b08034860c7
  | 7, 0, 3 => 0x1b8100b008401a0c700010100108034da0c700020160108000240c700010100b360401a0c700010100b35834d40c7000101007008401a0c7000101069008401a0c700080160108034500c700010100b0087c0011700010100b00840d00c700010100b0099c1a0c700010100b00840cc1970002016102c90c240c700010100b00938140c700010106508034c80c700010100b0098cc40c7
  | 7, 0, 4 => 0x118080b080348628700010100b00840ee0c700010e60139034500c700010100b00840ec097001180808008401a1a7000101075008401a0c700118080828940200d700010161d08034500c700010100b009d0b20c7001180808058041a3c700010107339034860c700010100b1e8401a7170002c02102c8a0240c7001180808058041a057001c0160108034240c700010106f08034860c7
  | 7, 0, 5 => 0x208100b08034860c700010100b00841020c700010100200841000c700010100b3f8401a0c700010167e08034500c7000000808058042a09600020160d1e10c240c700010100b080f8860c70001010513e8401a0c70002088010803424427001f00808059ec200d700010100b081d8f40c700010100b1c8401a0c700010100b009e41a11700010105700834780c700010100b3c0401a0c7
  | 7, 0, 6 => 0x10160123834500c7000101001080351442700010100b00835120c700010103f00984780c70002c020d1e0a0240c7000101601080f8500c7000101088008401a0c700010100b0091c4c0c700010100b008550e0c700010100b0087c1a11700010060b0087c1a11700010100b00a181a0c7000101073008350a0c700210080805804208370002ca40108034240c700010100b23834860c7
  | 7, 0, 7 => 0x10e044008401a0c700010160108035260c7000101073378041a0c700010102300840b20c700010100b08200860c7000101092008401a0c700010100b00841220c700020162c08034ec0c700010106f0083418117000101007008407c0c700010100b480351e0c700010100b47040ec0c700010100b008401a8d700004200d0d0a0240c700010100b008401a8c700010100b458401a0c7
  | 7, 0, 8 => 0x118100b080348612700010100b008402a09700010100b008413a9c700010100b008401a9b700020161d08034240c70011808082b804200d700010100b00a681a0c700010160108200500c700010100b00841320c700010100108035300c700010100b009382a0c700010100b300352e0c700010100200840b20c7000101096008401a0c7000112a0b008401a94700010100b0e87c1a117
  | 7, 0, 9 => 0x10102300834780c700010103f11804200c700118080805804e80d700010100b08164860c700010100b00841481970011808081f804206170028c100b00a881a0c7001181601080345012700010100b00841420c7000201601228404c0c7000201606138401a0c70001010012c8f0340c700010100b00841400c7000101044008401a9f700020164508034860c700278080805818200c7
  | 7, 0, 10 => 0x10100b0087d00117000101601080345009700010100b008cc7819700010100b008cc0a19700010100700840b20c700010100b009380a0c7000108852008401a42700010100b080348609700010107d08034340c7000880808058043e0d700020162c08034860c700020160123834240c700010100200834780c700010100b00840000c7000201601080f8240c70000008080580400116
  | 7, 0, 11 => 0x10b608010041a0c700010100b00898780c700118080800840b21a700010105108035580c700010100b1e8404c3b700011560b008401a0c700010100b008355411700010100b2784018197000101001080cc3419700010100b08035520c70001150080580420097000101044008401a42700118080805804b23c700010100b008414e0c700010100b530401a0c700010100b528401a0c7
  | 7, 0, 12 => 0x10100b00ad0200c700118080801004200d700010100700834780c7002cc10b2008401a0c700010100b008400011700010100b00841620c700118080811804200d700010a25008034500c70001010b0008415e0c700010100b241801a0c700010060b008401a0c700010100b008415c0c700010100b008406609700010160106814500c700010100b008401aad70001010100690c340c7
  | 7, 0, 13 => 0x10100b0e8401a0c700118080800834781a700010100b008417a0c700010100b009383c0c700010100108035780c700010160108035760c700010100b00ae82a0c70001010b9008401a0c7002e0100b008401a0c700010100b1c8401a0970001010b7008401a0c700010100b00ad81a0c700010100b0087cb2117000101001081a0340c700080060b008401a0c700010100b5a8401a0c7
  | 7, 0, 14 => 0x118080803804200d70001010010f8343411700010100b08035860c700010100b00b081a0c700010100b608401a0c700010100b00938420c7000101002009d01a0c700010100b008410019700010100b00834540c700011800b008401a0c7001180808058042026700080100b0e8401a0c700020168e16040ec0c70001010bf008401a0c700010100b5f0401a0c700010100608034340c7
  | 7, 0, 15 => 0x10100b00841000c700010060b00841000c70001010ca008401a0c7000107e0108184500c700010100b00a64780c700010e00b00840b20c700010100b00841920c700010100b3a034860c700011900b008401a0c700010108e081d8340c700010100b080358e0c700010100b1eb18200d700010100b08315880c700010100b009382a09700010100b0091c1a0c700208100b008401a0c7
  | 7, 1, 0 => 0x20ae0108034240c700010100108000340c700010100b24180b20c700010100b00840b20c700010060b00840b20c700010100b008340a1970001016012c8f0500c700010e00b00834780c700010100b00800780c700010100b00841980c70001010102c90c340c700010165200840b20c700010104400840b242700010100b00834680c702020160108035960c800010100127054340c7
  | 7, 1, 1 => 0x10100b008340a0c700010100b00b441a0c700010106f00840b20c700010100d1e10c340c700010165200834780c7000207e0108184240c700010100b008141819700010100b008401a09700010100b00835a011700010100b008542219700010103f008419e0c700010100b00b381a0c700010100208034860c7001180808058049c157000119a0b00834780c700010102308034860c7
  | 7, 1, 2 => 0x10105008035ac0c70002002102c868240c700354100b008401a0c700010100700840661970002016012291c1a0c700118080b00840b228700010100b08098860c700010100b00841a80c70011808080580420007000101051280401a0c7000101601080cc50197000101002009c81a0c700010100108035a6d2700010100b00834780c700060080805804200d700010060b00834780c7
  | 7, 1, 3 => 0x10100b00841960c70028c080805805000c700010100b0084100097000101007030401a0c700010100b1e91c1a3b700010160608034500c70001010d8008401a0c700118080805920c00d700118080805804200d700118080305804200d700118080b008347828700118080808034861a7000100e0108034500c700010100b00a002a0c700010100b00841ae0c700010106f00834780c7
  | 7, 1, 4 => 0x10100b008541809700010100b00840700c700010100b08035b80c700010100b00840b2097000000808058040a19600010100b00841a019700010100b008342a0970036c080805805b40d700010100b00b641a0c700010100b00a00780c7000c00808058042033700010100b00a000a0c700118080805af8200d700118080837804200d70001016010f8345011700010100b008406a0c7
  | 7, 1, 5 => 0x10100b00841c40c700010100b0083478097001180808058042080700010e00b08034860c700010100b00835c2e0700010105128040b20c700010100b00b7c200d700010100b00964780c700010100b00814b20c700010100b00ae81a11700010100b008401ade70202016016e8401a0c8
  | 8, 0, 0 => 0x10100b008401a000640000808058049c1006826000040402c0210740341900002020168e08034860c800010100b24004c00d0640000808058049e1006832000040402c021006831cf00002020160108035cc0c800010100b008342a3c06400146040402c02102c83200008058042072068481900002020160108035ca0c800010100b008401ae40640000808058401a59218320000471820160108034190000202002100690c340c8
  | 8, 0, 1 => 0x8c040402c02102cb80008080580420591e0320000805804200d0d048190000202016ee008401a0c800010100b00bb4200d06400008a80402c02102c83200004043b01601068f019000020201601758401a0c80000008080580420330cb800080805805d41006832000040402c02103183419000000101001068f0340c700010160108034b2280640000808008401a150d032000a30202016012703419000020201601748401a0c8
  | 8, 0, 2 => 0x10100b008401af3064000107305804200d09032000f2020201601080341900002020160108035e20c800010100b00840665906400008080580420da06832000000202016010809818e0002020163d008401a0c800010100b00840c20c0cc000080805804200d063c2000040402c024e068f019000020201601083141a0c80001010ef05804200d06400000040402c200d21831c000805804200d09030230000202d1c0108034500c8
  | 8, 0, 3 => 0x10100b008401a61064000080805804200d063de000a3020201601068f01900002020160108035ec0c800119ea040402c021006c000080805804200d52032000040402c02100683033000020207e0b08034860c80001010440580420590640000808058401a43060ee000047a0201601080341900002020160106b84780c800010105105804200d064000080800938200d0d032000040402c3a0108034190006d810100b008401a0c8
  | 8, 0, 4 => 0x115008058041a3c06400008a8040fc160108032000040402c027e080341900002020160108034189f8003f0100b008401a12064000080805804200d7d832000040402cca01080341900051810100108034340c800010100b0087c2000064000083f05804200d1403200000020200e010803418e000202c0210068a0183b800010100b008401a0c7d400008080580420f906832000040402c021006be01900023010100b008401a438
  | 8, 0, 5 => 0x10100b00c04200d064000080805804660d1e032000040402c023306814190003e010100b008401a0c8000008c0404004200d0d38000808008401a3c0d032000045402002100686819000020201700008401a0c8003fc0808058401a43064000080822004200d0610a000040402c021006b5819000001180808058041a3c700010100b00840b20c4e4000080805bf802100683200046020201601080342b0000202016fd008401a0c8
  | 8, 0, 6 => 0x12140805804200d064002124602020160108036000048402016010803419000020201601838401a0c800010100b00c18200d064000080805804200d8283200004041100210068681900023010100b00938200d800012080805804200d064000080800840660d0d032000040402c02103c8341900002020880b00834780c800010100b008401b03064000b0040402c200d21832000040402c021006b4c1900002408100b00834780c8
  | 8, 0, 7 => 0x80805a382076063800080805804200d0610a000042d8200210068681900010010100b008401a0c800010100b0087c200d0640021a040402c02102c8320004651810100b008401b00002020e644008401a0c800010100b00940200d064000080805920200d21832000040402c02102c9301900086010100b008401a0c8000000808058043e0d08b800080805c2c02102c832000040402c7a0123834190000202016010803422198
  | 8, 0, 8 => 0x10100b00840c0590640008c040402c200d21832000040402c021006c4819000020201601080347c0c800010100b008401b11064000080805804200d064420000805804200d090307700023010100b008401a3c800278080805804200c0cc0008c040402c027b08036000040402c021006c3c19000020201601080361c0c80011808a80402c021006c0000808058049c103b032000040402c0210390341900042118080805804200d8
  | 8, 0, 9 => 0x10100b008401a0c6940008c0405804200d140320009e02020164f08034190000202016018c8401a0c800010100b00842300d064000080805804200d0d032000040402c02108b8341900002020a20b280401a0c8000000808058049c15063800080805804200d8b03200046020201601080cc1b000020222a0b008401a0c800010100b008401a0c4a40000808058401a7621832000040402c02108a0341900002020160108036260c8
  | 8, 0, 10 => 0x10100b008401b1e06400008083982c021006832000040402c0210068323b0008e010100b008401a0c8004340808058041a3c064000080805804200d31032000040402cd6100690c19000020201601080353a0c80046c080805804200d064000080b008401a7614032000040446816010803419000020201601080341811800010100b008401a83064000080305804200d060460004602020880b008401b000020201601630401a0c8
  | 8, 0, 11 => 0x10100b009801a3c06400008089202c021006832000040402c024d080341900000010100b08164860c7000112a08058042059064000080805804200d91832000040402c021f08034230000202016100690cd40c800010100b00842440d06400242040402c021006832000040402c02104003419000020201720008401a0c800020163d00914200d0640000808058063e10068320010d020200210068681900051bd4100b008401a0c8
  | 8, 0, 12 => 0x107e7005804200d0640000808058049c100a8320000404004200d0d3901900002020160108184b20c8003d40808058401a43064000100b24004200d09032000040402c7a010803477000020201601081641819800498080805804200d064000080800840c00d0d032000000202c02102c8a018e0002020a20b00840b20c800494080805804200d064000080805804200d3d032000000202016010800018e0002020161d0803418118
  | 8, 0, 13 => 0x20160108034ec1206400252040402c021006832001280202016010803419000020201601080352e0c800010100b008401aaa064000080805a38021006832000047e020a20b080341900023434080805804200d800010100b2b804200d064000000404110021006909c00044a8201601068f0190007a810160108034500c800010100b008401a59064000080805804c60d1e032000040402c0210068324f000020207e44008401a0c8
  | 8, 0, 14 => 0x10100b00834c23c064000080828804200d0d032000049582016010803419000020207e0b00840c20c800118080805804206006c00000040402c906006831c00000200c16010803418e0000010100b278401a0c700010100b00834780c0cc00008081e804200d0d032000220202016010803419000000101601068f0500c7000101051058041a3c064000080b008401a15140320012a02020160108034190000001010100690c340c7
  | 8, 0, 15 => 0x4c4080805804200d064000080805806601006832000040402c02102c83085000022a0100b00938200c8004bc080805804200d064000080805804200d060260000404194021006868190000202c024e08034500c800010100b0087c2059064000080805804a0102c832000040402c021040030230000202016100690c192e8000125a08058401a430640000808058065810068320000404004200d0d0303300000010021006868500c7
  | 8, 1, 0 => 0x4d4080805804200d064000100b008401a430903200046020201601083681b00002020021006b4c340c800010100b008401a0c9a40000808058049c1019832000040402c021006831c1000020201601068541811800012660805804200d06400008a80402c200d21832000040402c0210990341900059810100b00840b20c80028c080b008401a280640000004041bc021006831c000002020161d0803418e0002021600b008401a0c8
  | 8, 1, 1 => 0x1010730580420590640008c040402c0210069860005402020160108034190000202016010f834780c800010100b009401a3c064000080805cdc021006832000049b0200210068681900002020160108274b20c800010100b24040c00d0640008c040402c021006866000040402c02102c8302300000118080b008401a2870011808082882c021006c000080b008401a3c14032000db23010100b008401b00002020160108164340c8
  | 8, 1, 2 => 0x1f08c040402c021006c00274040402c02100683200004040042072068681900002020160108036720c80028c0808058041a0c08c0000808058049a102c832000049c0201601080341900059810100b00834780c8000001001080343412063800084405804200d14032000000202016012383418e002c011f80b008401a0c80001010010f8401a1a064000080800940200d0d032000040402c020d1e030850000202c021019834500c8
  | 8, 1, 3 => 0x10103f008401a610640027e040402c021006832000040402c021006abc19000020201601084f81a0c800010100b00cf4200d064000080805804200d9e03200004041cc1601068f0190000202002100686818118003d40808058f4021006c000093b0402c021006832000040402c020d1e1881900023010100b008401a0c80000008080580420800638000808058041a3c06046000040402c020d1e0681900059810100108034340c8
  | 8, 1, 4 => 0x11f808008401a1a06400000040402c02102c831c00040402e86010803419000232cc080805804200d800434080b008401a28064000080805804200d0650a000040401c16010803419000a0810100b008401a0c800010100b008408e0d0640008c040402c02100690a000040402d1c01081641900054020160108034240c800010100b009ac200d0640008c040402c021f0803600046020201601280401b000a0010100b008401a0c8
  | 8, 1, 5 => 0x10100b008401a87064000080805804200da30320004602020e60b008401b00002020168e00834780c800010100b008401ad0064010100b00840c00d06066400040402c02100a8303300000010100b008401a09700118080805804200d08c0008c040402c021006a0e000040402c020d2c8f019000020201601085141a0c800010100b008401b44064000085b041cc160106832000040402d2001080341900004110160108034240c8
  | 8, 1, 6 => 0x11f8082b804200d0640000808058401a6121832000040402c024e080341900002520100b008401a0c800010100b009801a0c08c0000808008401a1a060ee000040402c7a0108098190002c010100b00840b20c800010100b008428e0d064000000404144a01006831c00040402c20c50690c1900000010100b00834780c700010100b008401a1506400008950402c200d21832000000202016010681418e00024cc100b00840b20c8
  | 8, 1, 7 => 0x1600808058041a3c06400008080580420330606600084020201601080341900002022980b008401a0c8000201601081801a12064000080803804200d060660004602020168e008401b000020201601068f018e080052c080805804200d064000080805804200d708320004602020160108034b30000202c0210068a01819800010a20b008401a28064000080805804200d0652a000040402c0210198343300002020160108036920c8
  | 8, 1, 8 => 0x20201601280401a0c0cc8000808058069c100683200004058043e10068a0190000202c025008034500c80028c0808059f8200d064000080824004200d0d0320000404004200d0d1901900002020160108035580c80000008082b804200d063800080805804205957832000040402c0210198341900002020174d008401a0c8001180808058042059064000004602020160108035c00040402c0210068f019000020201601080340a0c8
  | 8, 1, 9 => 0x10100b0093820590640000808058041a3ca2032000040402c021006d401900002020160108034420c800010100b009381a15064000080805804200d26032000040402c021f068302300000010100b00964780c700010100b008402a59064000080805805741006832000300202016010803419000020229e0b008401a0c800118b0040402c021006c0008c040402c020d1e032000040402c021006831390000002c0210068a0240c7
  | 9, 0, 0 => 0x2020160108034181184f010100b008401a0c802020160108034340c859810100b008401a0c8020201601081c81a0c802020160108034184280202016010f8401a0c8020201601280401a0c8024d8100b008401a0c802020160108034c20c8020201601080341819800010160108034500c702020a20b008401a0c802020163d008401a0c800010100b08034860c702254100b008401a0c8
  | 9, 0, 1 => 0x20201601080cc1a0c800118080805804200d702020160108034780c851810100b008401a0c8020201601270401a0c800010100b00834780c7020201601080342a0c800010100b00840b20c723010100b008401a0c82c010100b008401a0c800010100b008401a0c702020168e008401a0c802020160108034b20c802020e60b008401a0c8
  | 10, 0, 0 => 0x10100b008401a0c7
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
  | 0, 0 => 0xf003fff38007ff0000007fff8000078ff9fe00000007ff01ff01fc000000000380700c1c030003870bff8000000fffffff80000000000f01fc00003ff80001ffff80000003c00ffe00001ffc000001fffe00001e3f07c00000001ffc07fc07f00000e39cee01c030700c000e1c2
  | 0, 1 => 0xf1e00ffc0007ff01ffc0003fff3c3ff001ff03ff80381f0fe0f80c000038e73b8e71ccdc733073972bfffffffff0000000000000000000f003ff800007ff0000007fff800000000000e39c03071ccc00e1c2000038e738000000000000000003c07f00000ffe00007fffe000000
  | 0, 2 => 0xffe1f81f04718e333c70c8706f240000e39ce001c700000001ce400000000000380700c1c03000387083c001c7cee3838f371ccde31bcaf01fc00003fff00c1ffff8038708007ffffff00000007ffffffffff0000000000000000000000000000000000000fc1f83c7e0f1e0f9f3
  | 0, 3 => 0xfffffffffff07e0f1f83c783e7cc000000000fc1f83c700c000e1c2001e3f07c00000001ffc07fc07f3c387fc00fffe003f800ffff0003f0ffc007fc007ff0000007fff803c3ff001ffffe003fffffe0001ff000038e738000000000000000003ffff1c631ffffffffffffffffff
  | 0, 4 => 0xe39ce000000071c001c01c8001e3f07c3f07e0f007fc07fe03c0000e39ce1c638cc8e333e31a35000038e0000071c0000000739003ffffffffffffffffffffffffffffffffffffc7f8ff3e3fcfffc78f7ff8000000fffffff80000000000
  | 0, 5 => 0x38e7387e0fc3c3f0f7f070e43c00ffe00ffe003fffffe0001ff0000000000007e0000000783e000000000000e39c7330000000000000000000000f81f0e07c387c1833fffffffff1fe3fcf8ff3fff1e3d000038e7380071c00000007390003f80fffff001ffff80001ffffff
  | 0, 6 => 0xffffc718c78e71ccdc73307397280000e39cee01c030700c000e1c2000038e7380000001c0000000700000000000001c0000000000e000ffffffffff8e71ccdc733073972bffffffffffc1f83c7e0f1e0f9f3ffffc718c781f03c3c0f080f8f1bffff1c631ffffffffffffffffff
  | 0, 7 => 0xf003fff3b8e7ffcdc7337ffff280000e39ce001c700000001ce400fffffffffc0000001ffc07fc07f3fffffffff03e07c381f0e1f060c001e3f07c0000000000000000000000000000e39c73371ccc00e1c2001e3fe7f80000001ffc07fc07f3ffff1c6311fe3fcf8ff3fff1e3d
  | 0, 8 => 0x1f80078007c0000000000ffffffffffffffffffffe0000000000000000000000003fffffffff001ffc000001fffe00ffe1c0f83fffffffe003f803f80c3c00ffe000000000000000000000000000003f07e001f83c783e000007ffffff00000007ffffffffff
  | 0, 9 => 0x3807000000001c70007007200000e39ceff9ff3f7fcfdfcfdfbffffc718c7f1fe3f3f8fcf8fefdc0000000001c0380c0e031e01831fffffffffc0e01c0c07030701023fffffffffffe07ffffffe1f07ff000038e73b8e700c1c73300387080078fc1f0fc1f83c7fff1fff9ff
  | 0, 10 => 0x3f0000000000000007fc00000078fc00000000007ff01ff0000001e3f07c00000001ffc07fc07f3ff8000000ffffffff00c000e1c2000038e73bfe71ccdff3f073972bc07f000000000000000000000000f1e3fffc0007ff01ffc07fffff00000fc000000000000001ff0000
  | 0, 11 => 0x38e0038e71ccdc7330739003c3ff001ffffe003fffffe0001ffffffffffffffffffe07ff87ff83fff8703e0ffffffffffffffffffff01fc00003fffe0f1fffff83e7cfff87e3fcffffffff800fe00fe03ffffc718c4718e33238ccf8c68d7ffff00000fffffffffffe000000
  | 0, 12 => 0x3f0700c1f83c003870bfffffffff000000071c001c01c8f0ffff07ffff800ffffffffc07fc0078001f000000007ff000001fcffffffffff8ff1fcfc7f387f9f380000e39ce038070301c0c1c0408000038e0000071c000000073900000000000000000007e001e001f0
  | 0, 13 => 0x7e0000000783e003ff8000000fffffff80000000000ffffc0fffffffffffffff803fffc0078fc1f000000007ff01ff01fcffe1c0f83fffffffff83ff83ffcc000000000fc1f83c000f000f8030fe03ff83c007fffe00007fff80c0000e39ceff9c73f7fcfc1ce5fb
  | 0, 14 => 0xffffc718c7ff8e3fffffff8c6ffc0000e01c0000000071c001c01c80f003ff800007e0000000783e000000000000001f80000001e0f8000f003ff803f07fff1f83c7ffffcc000000000001f80000001e0f800001e3f07c0000000000000000000000000000e38000071ccc000000
  | 0, 15 => 0x3807000000001ff007f007e000000000000000007e001e001f000003f0000000000000007fc00000078fc1f0ffffffffffffffffff00000000000000001ffc07fc07f3ff87006011c638cc80032001a01fffffffffc0000001f80078007c000780000000000007ff01e001f0
  | 1, 0 => 0xffffc718c4018030200c080c0810000000000001f8007e001e0f9f0ffffffffffff81fffffff87c1ffc0000e39ceffffffffffffffffff00000000038e71ccdc733073972bff8000000fffffff800f000f803ffffc718c4718e33238ccf8c68d40000e39cee39c73371ccc1ce5ca
  | 1, 1 => 0x1e3f07c0000000007c007c00300078ff9fee39c7337ffcdffe5fefffffffffc018030200c080c0813fffffffff0000000000001c000000000000000000001c0000000700000000000ffe003fffffe0001fffffffffffc000000007c007c00303c00ffe00001ffc000001fffe00
  | 1, 2 => 0xffe1c0f83c0f81f0e000380018000000ff800001c70000001ffe400ffffffffffff80001ffff8000003c07f000000000000000000000000f003fff38007ffcc00007ffff283c001c600001ffc000001fffe00ffffc718c4000e300000078c6803fffffffff03e07c3fff0fff07fc
  | 1, 3 => 0xf003fff38000000000000000003ff80e39ceffffffff1ccc1ce5cafffffffffc718e33238ccf8c68d7ffff1c631000000000000000000001e3fe7f8000000000000000000000000000e01c0307e0c1e0e1f2000038e7380e71c0c07030739023c07f001f0ffe00007fffe0001fc
  | 1, 4 => 0x3fe73b8e71ccdc73307397280000e00000000000000001c000000000000000000000000078000000000000001c638cc8e333e31a35ffe0000003ffffffff83c783e7cc000000000fc1f83c00000000000000038e73b8e71ccdc73307397280000e39cefffc73fffffe1ce5ff
  | 1, 5 => 0xf00071800000e300000078c68000000e39cee38000071ccc1c01c8ffe038e738000000000000000003ffff03ffffffffffffffe00fffff0ffc000c7ff80033ffff80000d400000000003e07c381f0e1f060cffe1c01807ffffffe003f803f80fc07fe39cefffc7337fffe1ce5ca
  | 1, 6 => 0xfe03ff8c4007ff3200007fff8d4000000000ffff83ffffffe0f9ff001ffffffc0000001ffc3ffc1ff00000e39ceff9ff3f7fcfc1ce5caffe03ff803ffffffe00007fff8003c0000000001ffc000000000000ffffc718c4700e030380c78060c7ffffffe311c7ffcc8e333fffe35
  | 1, 7 => 0xf003fff00007ff0000007fff80000000000000000007ff01ff01fcffffc718c4718e33238ccf8c68d7c07f001ceffe00337fffe0001ca0fe03ffffc007ff0000007fff8000000e39cefc1f83c7e0f1e0f9f30f003ff8000071c0000000739003ff8000000fffffff8000000e000
  | 1, 8 => 0xffe0000003ffffffe003c003e00c0078fc1f0000000000000000000ffe1f8ff3ffffffffc73f873ff2c00000380ee39c733000cc00e402ffe1c0f83fffffffe003f803f80c000000000fc1f83c00001e0f800001e3f07c0000000000007fc0003c07f00000ffe00007fffe000000
  | 1, 9 => 0xffffc71fffff8e3fffffff8c6ffc000000000000000000001e00000f01fc000000f8000007c380000000000e39ce001c70071c001ce5c8000038e7380000000000007000000000fc000001f80000001fff800000038e73b8e71c01c7330739003c07f00000ffe003fffffe0001ff
  | 1, 10 => 0x38e73b8ff1fcfc7f387f9f3bc3870000fffe003f800fe000003ffe0000003ffffffe000000000000000e39cee01c730700c01ce5c2ffffffffffff800ffffff80007ffc3ff001ff0000000000000000000000000003f1fe3f3f8fcf8fefdffffffffffe01c030700c000e1c2
  | 1, 11 => 0x3fe7fcfdff3f7f3f7efffff0000000000000000000000000003fe738000000000007fc0003ffff1fe3ffffffff8e3ffe3fe370000000003fffffffffffffffffc000000000fc1f83c7e0f1e0f9f30000000003fe7fcfdff3f783e7cc3c00e3800001ffc0000001ce400
  | 1, 12 => 0xffe038e7380000000000000000003f80fffff00007c3800001f060c00003800000000000000007000000000001cee38003371ccc0001caf01ff8e003fff1c01ffff87390000000e39cee39c73371ccc1ce5cafffffffffc0f81f0e07c387c1833fffffffff000000000000000000
  | 1, 13 => 0xf1e3fffc3f07fff1fffc7fffffc0000fc000fc1f83c7e0f1fff9f300003807000000001ff007f007e3fffffffff03fffc381f0ffffe0c001e3f07c0000000000007fc00000000e3800fc1ff3c7e0f1fcfdf3001e3f07c00000001ffc00000000000000000fc000007e0f1e001f0
  | 1, 14 => 0xf003ff800000000000000000000000703e0f0000000000fe00fe03ffffffffffffffffe00000000003fc7fffe00ffffffc7fffffffff30000000000007fffe00007ffffffff80e39cefffffffffcfdfcfdfbffffffffffffffffe07ff87ff83c000000000000000000000000000
  | 1, 15 => 0xffe1c0f83fffffffe003f803f80c0000ff9cee39c73371ccdffe5ca001e3f07c380700c1fff07ff87fbc07ffc1f0ffe00007ffffff01fc001fc718c4000000038ccf8c68d7ffff000000000000000000000000000000003f07e0f1f80078007c3ffff1fe3ffffffff8e3ffe3fe37
  | 2, 0 => 0xfffffffffffe7fcfdff3f7f3f7ec0000e39cee39c7337fccdfce5fa000038e7000071c01c7000739723c07ffc000ffe00007ffffff000000000000038e71ccdc030003870bfffffffffffe07c3ffffe1f060c001e0000000000001ffc078007c0000000000001ffc000001fffe00
  | 2, 1 => 0x38e0038e71c01c73307390000000e01c0e01c03071cc01ce1cafffe3f07c3fffffffffc07fc07f3ff8000000ffffffffffffffffffffffff1fc4718e333ffccffc6ff7fc7ffffceffffff37ffffffffcaf01fc00003ffffffffffffffffffffffffffffffc7337fffe1ce5ca
  | 2, 2 => 0x7e001f800783e7c03c0003e00001ffc00000000fe000f003fff3bfe7fffdff3f7ffffec0078fc1f000000007e001e001f00f003ff8000071c00000007390003f8003e0f001ffff8000000fe030000000003ffffffe003f803f80c0000e01c0000000000000000000
  | 2, 3 => 0x1e3f00000000001ffc07fc00000000e39cee38000071ccc00000000003f0000000000000000000003ff80ffe00ffffffffe0f1fffff3fffe3fffc3fffffffffc07fffff03c78ffff0001ffc000001fffe0000003f00000000001f8007fc07c0000000000fc000007e0f0000000
  | 2, 4 => 0xffe03ff800000000000000000003fffffffffffffffffff01ff01fcffffffffffffffffe00007fff8003c00ffe00001ffc07e001fffff000003ffffc000000000007fffffc000000000e01f830700c1e0f9c2ffe038e003ffffffe00000739003fffffffffe39c7337ffcdffe5fe
  | 2, 5 => 0xffe03ff803ffffffe00000000003ff8703e0f000000000000000000ffffc0f83ffffffffffff803f80c0078e01c000000007ff001c01c8f0ffc007ffff800ffffff80007ffffff00000ffffffffffffe0f9f3fffff8e73bfffffffffff873972bc3ff001ffffffffffffffffffff
  | 2, 6 => 0xfffffffffff07e0f1fffc7ffe7fffc7fffe00fffffc07fffffffe00ffe03fff3bfffffffc7337ffff2bfc7fffe00000000000000000000ffffc718c7ff8e333fffff8c68d4000000000fc1c0307e0f000e1c2ffe038e73bffffffe0000000000000780000000000007ff00000000
  | 2, 7 => 0xffffc007fffffffffffff80007fc000000000fc1f83c7e0f00000000f003ff803f07e0f1f83c783e7cc0000000000000000700000001c0ff1ffff803ff80001ffff8000003ff8000000fffffff80001e0f8000000000003f0000f1f83c00007cffffffffffffff83c7ffffe0f9f3
  | 2, 8 => 0x7800003fffffffff001c700000001ce400001e3fe7fb8e71ccdc73307397283c00ffe0000007c0000001f060000003fe0000071c0000007ff90003c78ffff0000000000000000000ffffffffffffffffe07c387c1833ffffffe00fffffffffffffffe00
  | 2, 9 => 0xf1e3ffffb8e7ffcdfff37fffffbfffffffff000000000001ff0000001e3fe7c00071c01ffc07ff97f3fffffffff001ffc07ff01fffffcfffffffffffffffffffff800000000000000000000000000000000000003807038e00001c7330700723c07f00000ffff8007ffffe0f800
  | 2, 10 => 0xe39c73371ccc000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9f2b7fff3b2d7ff894d77ffffd0956f9ff9fea6b4d77fff89ffa1fe224489294fc0780e1e038493c78fffc092128fffffffa4a0092009cfa5fdb7b5fffecaa1ffffd277c8ebd36ffe53d95ffe85a5f7ffff63449e3f07c09292557ffc07fc87f04489e39cee21c432710c824e1c2
  | 0, 1 => 0xcb9700ffc1b7eda57b6958037ef14ac924bac4abf80393a59e4f84c112278e73b8e71ccdc7330f3972bfffffffff921242a490a90091238f093ff801257ff004955ffff9004009618c6e39c23071ccc2ce5c23366f9ef7e48490a9242a402448fe07f49484ffe92807fffe494e00
  | 0, 2 => 0xaa43b81f04e31c665c70c8f0ef2664adebdcecb5d7a2535de7def42000008210b80700c1c030093870a78ad1c7ceaac38f36399bc31b8af81fda731bfff4ac1ffff9b7bf08003f6ded700000005b5ff6dff63224489294e40480a12028402448c891224a53fc1f83c7e0f1e4f9f3
  | 0, 3 => 0xfffffffffff87f0f9fc3e793e7cc890020842fc1f83c740c0a4e1d266debf2fced2da5f7ffe87fec7fcd1a3fc00f920496a125a9ff204370f6c007ff6d36fa96d7fbfdbd8dc3db001ffb6a003fedaa80001bf112278e73a08410890422002040b3264184206dedbd5b6f56ff6edc
  | 0, 4 => 0x55b02484a29ad35de928024802704489e39cea29453371c883ca1ca66dab62e8f62ec5a607fc06f603c4489e39ce8e71ce6c739ac38b1689093af0012575e0049559f7b90376eddb5ac6fedfd7b7f5eff6edcfffff7def47f8ff3e3fcff6c78f7ffd2b6b7bfffffffecaa19291bf
  | 0, 5 => 0x3366f1ce747e0fc3c3f0f76070e63c24ffe0024b2415a4a0100909caa4d9b794f657eaa1697dfb7fd8d56c092128e7bcf77a4a0092009c224489294e47c8fa723e9c6e5cbf76eddb5ac0fe1fc787f1edb0e1c3366f9ef7f4c79ca9653b4f3d58c1f80b6b7b0016d7f80001b6b1ff
  | 0, 6 => 0xeedd8718c5c638c64e3194f1d3a4cd9be7bdff21e43a790e924f1e3112278e73a88510c9c4220928708891224a53d01e028580e124f163ffffffffffce79cede73b4f3d7af76eddb5ac6e0dc1637058e468d0cc990e318b81f03c3c0f089f8f1bbb761c6317defbddbef77ff7efd
  | 0, 7 => 0x9f2b7fff3baf7ffcdcf77fffff284489e39cec31c722514cc3ce542fffffffffedadb5ffffea7fec7ff76eddb5ac03e07c381f0e1b060c449e3f07c00000001240040004804489e39cee39c73371ccc3ce5ca77feffeffedadb5ffffea7fec7ffbb761c6311de3bcd8ef37db1e3d
  | 0, 8 => 0x224489294ed05a0f1f828792c7cc0000000006dedbd5b6f56ff6edcfff02484a2dadb5fe92802480273fffffffffdb5ffea5b5ffffff63bb61c0f83f6d6daa8003f803780e3c24ffe00001240000001009000224489294ff07e0a1f83c793e58c002d4948400000001355e6d6e40
  | 0, 9 => 0x44923c07809292557d7802f88770cd9be7bdfff9ff3f7fcfdfcfdfbeedd8f39cff1fe3f3f8fcf9fefdc8912042111c0380c0e031c01831ddbb76d6b00e01c0c0703060102376eddb5ac27e07d7a5f0e1b069c112278e73b8e718c9c7330b397099b7afcbf3fcbf97dffff1fff9ff
  | 0, 10 => 0x8c093f50012536f004955ffdb9011278fc1a024a4955fff01ff20dc469e3f2fc092da557ffc07fec7f3ffc0b296affffffff4ac0b6e1de3366f9ef7ffe7dcedff3f5f3f7afe07f49484db492805b5fe494e00cf9f3fffc1b7fff57ffd5ffffff01020fc000000494012501ff2040
  | 0, 11 => 0x112278e6338e71ccdc7330f39321cbdb24bffb6b203fedaa90091bfbb6bd2fa3f6d6daa8057f827780eed8703e0ffffffffb6ffefffedffa5fdb7b5ffffeaf1fffffb7ffceed8fe3fcfdb5b6aa410fe00df03eedd8718c4718e33238ccf0c68d7ffffdb5acfffffffffffedb4e9c
  | 0, 12 => 0x224489294ff07c0e1f83c593e78ffffffffffb29653b79ca93cb1eb74feff07feda925ffffea7fc87fd0258001f024a0015eda000001bcddbb7ef7bb8ff1fcfc7f38ff9f384489c318c038070301c0c180408010038e0010471c0041110f3910000102405024048147e001e421f0
  | 0, 13 => 0x8a091b7801257ea004955fb7f903ffd0b6178fffffffeca019201bc73f6c0affedac90ffb6aa00246fd1278fc9f2a4b4975fff81ffa1febb65c9f97ffd7faf9f83ff93ffcc890200a03d81b028000f000d8038f693ff82d257ffa84955ffff90cc59be39dff79c73f7dcec3ce5fb
  | 0, 14 => 0xeedd8718c4f38e376baccf0c6af40008e01c0208411171c003c21c88f093ff801257fa004955fb7f900891224a53d81f8285a0f1e4f963af4dbff94ff57fff1f97dfffffcc080024a00481f80012051e4f84066debf2fce40480a12428402448e602d49484ebc928073dde494e00
  | 0, 15 => 0x44963d07c09292557ff807f887f11250b417024a4955fea01f621fc44983f04809292556dbc07fc83711278fc1f06dedbd5fff57ff6ffc00000000009292556dbc03fc8372a90600601184308800032001a01fffffffffed85b0f9fc2a792c7cd1278fc1f024a4955fff01ff21fc
  | 1, 0 => 0xcc99061080018030200c080c0810891224a53fc1f83c7e0f1e4f9f3fdfff6d7fedf81fffb7eb86c1efc4489e39ceeffdff7f7fdeffefde00000000018630c44c3110f19323ffc292b2bfffffffa4af092d89feedd8f39ce71ce3b338ecf0e6cdccd9be7bdff39e73b79ced3cf5eb
  | 1, 1 => 0x449a360680028050607c006c003156f9ff9fee7bcf77fffcdffe5fefffffffffe49c93ab24eac0e4c9ffffffffff921652a594a93cb16344902c05809292557d2802d8877000000000024a0015a4a0000009cddbb76d6b00a8150e07c206c00323424db400494dfc012556ff6e40
  | 1, 2 => 0x992140d0300d01a08000380018023424ffc00495dfc012557ffee40ffffffffffffedaa9ffffd277c8fe97f6ded79212028490a900912307202dad28005b5cc00006dac72a38241c600494fbc012557ff7e40eedd8718c4610e320284cf0c688776fdff5fc27e4fd7fff0fff27fc
  | 1, 3 => 0x9f2b7fff3a08490890422402440bffc9f39eeffffffff5eccbee5defffffffffe79cf3bb3ceef0e6cdfbb761c63110020080802100102177feffeffe48490a9242a402448c891224a53f41e83c7e0e1e4f1f3112278e6310e71c0c47130f39121c25b001f4b6a0015edaa80001bc
  | 1, 4 => 0x152a7fe73b8e71ccdc7334f397291240f012024a4955b4e00be20dc44902d04809292556da807d883700000000000c618c486312c30a14fff4adadefffffffffabc7dbe7fc891224a53fc1f83c6c0a18091b3132279ef3b8e79ccdc7334f3d7284489e39cee7bc737f5ecc3ce5de
  | 1, 5 => 0x8e09071800210e3000844f0c68004489e39cee39c73371ccc3ce5cafff6fdeffe48490a9242a402448fefdf03ffffffb6bfedafe00dfbff8dfd252d7ffa4a33ffff92538d400000000001e03c180f061b060caa41801805652ca20001d8017807e4ffebdcefffd7b37fffe7defca
  | 1, 6 => 0x8fc93ff8c5257ff324955ffff9d4891224a53fcbf83dfeaf1e4f9ff449f7f57d09292557ffc3ffc9ff0cd9be39ceff9ff3f7fcfcfceddafff93ffca3ffffffedbd5ffffb723c24db400495ffc012556db4e00eedd8718c4700e030380c70060c7bf76ffe315d7ffcc9e777fffe75
  | 1, 7 => 0x8f0b3fff01257ff014d55ffffd0112409012024a4955b6f00ff20dccc99061080318631218c4b0c2851c0db001ceb6a00336daa800018a07e02dadec005b5a800006dac58ccd9be7bdffe1fc3e7f0f9e4f9f38f093ff801257de004955df7f903ffc0b2928fffffffb4a40b6e0dc
  | 1, 8 => 0xbb6080a82f6d6daa8003c003600d1278fc1f024a4955eda019201bcbb63f8ff3fef7deedc73f8f3ff2c44810380ec318622000cc00c402992140d0312d25a0800178013800891224a53fc1f83c7e0f1e4f9f3449e3f07c09292557ffc07fc87f3e07f69cc6fff92a07fffe49cf02
  | 1, 9 => 0xfeffc71ffefb8e3ffbeeef0c6efc891224a5390168285a0a1e4b163d81b5252112fa4a004fd792538004489e39cee39c73371ccc3ce5ca112278e73a085148945220f2850a3824fde00495fbc012557fffe40112278e73b8e71c89c7330f3950be07f49484ffe9295ffffe494e9c
  | 1, 10 => 0x112278e73b8ff1fcfc7f38ff9f38c1830000f920002a000a8000003fff02daca3ffffffe928064a42704489e39cee31c732714cc3ce5c2fffffffffedac90ffb6aa40246fdc3db001ff920002a490a8000123224489294ff1fe3f3f8fcf9fefdfffffffffff21e43a790e924f1e3
  | 1, 11 => 0x1b636c54db153f1b363fffffffff921242a490a9009123152a7fe73a08535894d627fe850aedb70fe1fdb5b6aa0a1ff41de23224489294ff7feff7fbfdffffffc0000000006c0d81436050e468d03366f9ef7ffe7fcfdff3f7f3f7ee3c24fbc00495ffc012556ffee40
  | 1, 12 => 0xfff27ce7ba48490a90422002040816809212800005438000012000c0000380000001040041000f081004089001cea2800336188800018af91ffaf213fff5e01ffff9f7b9004489c318c638c71331c4c3c64c8fffffffffe4fc9faf27ebc6e5cbf76eddb5ac020040201008000000
  | 1, 13 => 0xefdfbfffcff7ffff7fffdffffffc9932fca53fc1f97c7e5f1fff9f300063907409212455ff007f087e37eedfffac4bfffc393f5ffffe4c449e3f07c000125016d407fc85808d12e7a53fd1ff3c7e4f5fcfdf3449e3f07c09280001ffc05240480801224050fc0d8147e0f1e469f0
  | 1, 14 => 0xaf4dbff94e40490a12028402448c000701e070000000000fe00de03fffffffffffffffffb6aa64a46fffd7fffed7ffffffc7fffffffff30000000000001255600002d88373ffdbf7bfffffffffffefdfefdfffffbf6febf6fedfae07ff86f783c000020842801002040080008102
  | 1, 15 => 0xfff1e4fcbfffffffe92bfa4b7a7c54a9ff9cee39cf7373dcdffe5ca449e3f27cb92f25d7fff07ff87fbf27ffd5f4ffedbd5fffffff6ffc000d8318440000000284cd046887ffffdb5ac921242a490a80000002244090143f07e0f1f80079087c3fff71fe3fdf7beee8e3ffc3de37
  | 2, 0 => 0xfffffffffffe7fcfdff3f7f3f7ec4499e79dee79cf377fccdfce5fa010238e7018671c45c7110f39723f07ffd484ffedbc07ffffff6e40112028a52b8e71ccdc2300d3872bf6ffdb5acffe97c3ffffe5b4e0c401e1b03409292051ffc07b487c0000000000494dbc012556ff6e40
  | 2, 1 => 0x110278e2138e71c01c7330f391000008e09c2e09c13171cc03ce1cafffe3f87e3fffffffffc07fc87f3ffc092128fffffffb6f56ff6edceedfbf1fc4f39e777ffccffceff7fcfffffceffffff37ffffffffcaf81fd25213ffb6f57ffffbfdbb73fffffffffffff7bb7ffff7dffeb
  | 2, 2 => 0x204092941b07e051f814793e7c22c0403e00495b6800005600de00bf6fffff7fff7fffdff7ffffffed1278fc1f024048147f001e421f08f093ff8010479c0041114f3d1000d8002a0b001242a0000000900300000000012524a00001580138000008e01c0000000041000000100
  | 2, 3 => 0x441e3f02009292501ffc07fc81004489e39cee39862271ccc08c50204083f0000000000000004000003fff6fff7bffffffffeff7ffffffffff3fffe3fffffffffd5ffffff33e7cffff0495ffc05b557ffff60040c3f01409012551f9407fc87c0891224a53fc1b0287e0f140d923
  | 2, 4 => 0xfff93ffca248490a800004024003fffffffffffffffffffa9ffb1fffffffffffffffffffffffffffffe3c34ffe506d5ffd47e557fffff0000009294c00000000000492c58c080024a42e81f830720d1e4f9c2fff03ce4a3ffffffed3912fb9373ffffffffff7bef7ffffedfff5ff
  | 2, 5 => 0xfff93ffca3ffffffe928064a4272ed8703e0f921242a000a8009003fb7fd2fa3fffedaa9ffff927780d0078e81c024a41117ff007d21c8f8ffd257ffffa4affffff9253effffffffffffffffffffffffffffffffffef7bbfffffffffffbffbf79c3db001ffffedbffffffeff6fff
  | 2, 6 => 0xfffffffffffaff5fffffe7ffe7fffc7fffe84fffffc07fffffffe40fffb7fffbbfffffffdff7fffff7bfc7fffe849212400490a9009000fedfd75ad7ffaeb33fffff2d78d4801220842fc1d0307e0f064e9c2fff27ce7bbfffffff96a224a06791278d81a024a4955fff00db009c
  | 2, 7 => 0xfff6e487fffffffffb6aa24806fc891200000fc1f83c7e0f0c04890af4dbff94ff07f0f1f83c793e7cc0000200402004010700002421c0ff1ffffa13ffeda01ffffd277803ffc0b6b28fffffffb6a51f6f8dc204480014ed0000f1b02800006cffffffffffffffebe7ffffedfff3
  | 2, 8 => 0x90000001200048007908103fffffffffd31e72a594ed3cf56355be7fe7fb8e71ccde7334f397aa3424db40001407c0005061b060005083fe0010473d0049517ff91033e7cffff0001240049001009120fffb76d6b3ffffffe97c3a6c1a73fffffffacfffffffffffffffedc
  | 2, 9 => 0xdfbf7ffffbbffffdffff7ffffffbfffffffff9216d6a5b5a9ffb163459e3fe7c196f3d57ffd17ff97f3fffffffffffffffffffffffffffffffffffffffffffffffff6f7efc080024a0000120000000100900010027847138e30c45c7330f19723e87f6de84ffffa807ffffedfe40
  | 2, 10 => 0x4489c318ce39c73371ccc184488
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 110 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 110 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 337 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 337 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 337 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 337 then wireAt i else 0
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
  | 6 => 2
  | 7 => 96
  | 8 => 134
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x86260a9358318af1
  | 7, 0 => 0x7318b3506eedf2db6e295eb96e1219f96cf2899a6b7f01cc65a3f96a64e7d4c563e67dd563e0daa363794d0761c4ca095e7a707459f643b9583bc269554f41b652d7e4e8527949cb4f3dc68f4f0792e54cafc42b49d14abc4969bd2046ccef2a4062af313e02b9c43da1925e395d73d2373c43c5347febe233a2557d3315346130e2f8b83056d5992bb7946e2ae9074229e3487528a985ec2894550426bde4b6267858ab2604191422ee6797221d02492192358f1e107f421bf5e1041935201219011df9182592c01720c06616f60d79137d159a1297dbf8120d0f3e101631ce0e657e930cd1423409f56c9e08c240fe0653c13a03ab2eb50394b2c901c0a2e7
  | 7, 1 => 0xfc5978d2f264f621f10f8f43d8c02ba6d72631afd4e71ac7ce143b7dcd9d00ceca3cff01c639282cc5321e52bd816734ad3ce00baafa63baa454e1279a552cae956f33f79113a2ba90faa9728d44168d8aa6c8a8848f9194847892e484554d6183134f6282649a2080b062337f7740317b72c8097b699484737a60f9736600f4
  | 8, 0 => 0x493fdda94881287348262bfc47aeab824518904744a1f9124273a13c41579f7d41270551404bf1993ff68f7c3f3c68383eeef4383eaffdf93dd5d1c1378e462f36c21e2336b8da2f34f24128326090e2321af59831e4c1ee30f8a7682e8161812c54b4db2b6edaf12a92cbe42a134ad929c14690299e18fb28c93b4a281f543527b71d742603f20d2406283b20e76f151f1de2f31bfa5e071aea0a4d19d9378519cec221168f19c113d5d67113741cbf12afea6012859ef0120d0f3e1133706110fb98ac0f0eb80d0e0815b50c773f860b0609310ab35a530a944c7d0a7c280e0a79ceff09b19a3509362f25090539cd0542e9eb039fa6b501dbcf080028e6e6
  | 8, 1 => 0xcb4cccc0c74fc98cc749d4ecc56e85b2c2f82f95be9151c1bca76cc7bc61b383b8c5c946b54ee1f2b5416367b36f1e86aba72f48aa179779a9950cc8a9167427a6132c8fa1f939249d74f3089af4a6149953801d8d7050208bf9ac1f890870db80f867437be7163e7be224367ba151157b9511f57761408c76f5200b76104223712eded370c409cc6ffb47d66fdeeb236e9f6f316dc9ac696d7021b169a020e96905f1de687be4eb6633c4bb661c891c63e0daa3623d59bb5f9c88fb5e7a70745e46c38d5ccd195158d9d41757897d1856cab36254faa4b653a138d55259d3f651fdb13b51e8ca484fb656414f0792e54d1f0d0a4c976bcf4b8bd0864b7de220
  | 8, 2 => 0xf4ea3e47f2721ab8dfdc66f4df632782dd4e61d9d64c5e49
  | 9, 0 => 0xf4ea3e47c2f82f95aa1797797b9511f519d9378512859ef00542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x318849006010d201
  | 7, 0 => 0x204000001080800000010001c20000048400000000080006100001902000001840000050800004c101000982020000000000090800000a101000142038c42480000000000008c10100004200000000040000000800000010000000000230403086a9008000c101000000000031040400000000000e101
  | 7, 1 => 0x14202004244000001080800000000002c200000000040007080800021010000c20200000004004008000006101000000020000000400060808000000100000001802548000001080800000010000c202000000000004080000c01010002c20000000000000908080012100000982020000840400050800000e101
  | 7, 2 => 0x24202000584040000000800061010002c2000032040400070800010d101000000000000840400000000000610000000002000084000005080800161010000000000058404000508000000001000000000003840400090800000e100001182020005840400030808000a10000180202000584040000000000c4101
  | 8, 0 => 0x200058400000508000000000000000000000840400000000000000000000002000384040000000800161010000c202000000040000000800000000000000000000004000000000016101000000020000000000000008000000100000002000000000000000000000000000000000000000000000080002101
  | 8, 1 => 0xc20000038404000b08080000001000000020001840400010800000000100000002000184040000000000000010010820000300404000000000000001000000000000840000000000000e10100004202000000040000000800061010002c202000000040000000800000010002420000000004000000080000001
  | 8, 2 => 0x2000000040000000000000000002c20000000000000708000000001000000000000000000000000000e10100000002000184040086880800000010002c2020003840000070800008c10100000002000184000000000800000000012a200000000040001080800000010001c2000000000400050808000e100
  | 8, 3 => 0xc20000000000000000080000000000000020000000000000000000e10100004200000000040000000800121000002420200000004000000080000001000242000002840000000000000e10000000000000000000000000800000010000000200000004000b08080000001000000000000000000090808000e101
  | 8, 4 => 0x800021010000000000048404000000000000000
  | 9, 0 => 0x40000000800000010000000000000000000000080000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 8 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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
private theorem z6 : ∀ i, 0 ≤ i → i < 48 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
private theorem z7_336 : ∀ i, 336 ≤ i → i < 348 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 336 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 348 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336)))))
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
private theorem z8 : ∀ i, 0 ≤ i → i < 416 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split z8_256 (range_split z8_272 z8_288))) (range_split (range_split z8_304 (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)))))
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

def target (x : Fin 7 → Bool) : Bool := (340277154262421368949399053905814388736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100305__k11_aux

theorem PEqualNP.Outside.V_meta_100305__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277154262421368949399053905814388736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277154262421368949399053905814388736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100305__k11_aux.upper, PEqualNP.Outside.V_meta_100305__k11_aux.lower⟩
