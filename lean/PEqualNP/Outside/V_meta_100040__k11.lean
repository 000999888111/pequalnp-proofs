import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100040__k11_aux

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

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xececcccca0a00000a0a0000000000000ececcccca0a00000a0a0000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffa0f000ffa00000a0a0000000000000ffa0f000ffa00000a0a0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffecfcccffa00000a0a0000000000000ffecfcccffa00000a0a0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_119
def pairsG : List (Nat × Nat) := [(21, 53), (21, 85), (23, 55), (23, 87), (34, 98), (35, 99), (37, 53), (38, 102), (39, 55), (39, 103), (49, 53), (50, 114), (51, 55), (51, 115), (52, 53), (54, 55), (54, 118), (66, 98), (67, 99), (69, 85), (70, 102), (71, 87), (71, 103), (81, 85), (82, 114), (83, 87), (83, 115), (84, 85), (86, 87), (86, 118), (96, 98), (97, 99), (100, 102), (101, 103), (101, 117), (112, 114), (113, 115), (113, 117), (116, 117), (116, 118)]
def r1sG : List Nat := [21, 21, 23, 23, 34, 35, 37, 38, 39, 39, 49, 50, 51, 51, 52, 54, 54, 66, 67, 69, 70, 71, 71, 81, 82, 83, 83, 84, 86, 86, 96, 97, 100, 101, 101, 112, 113, 113, 116, 116]
def r2sG : List Nat := [53, 85, 55, 87, 98, 99, 53, 102, 55, 103, 53, 114, 55, 115, 53, 55, 118, 98, 99, 85, 102, 87, 103, 85, 114, 87, 115, 85, 87, 118, 98, 99, 102, 103, 117, 114, 115, 117, 117, 118]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [78233220756834, 42980934509109, 78164767629909]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc65403db
  | 5, 0 => 0x254f94a3
  | 6, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f000f000f000f000f0aa00aa00aa00aa00aa00aa00aa00aaff000000ff000000ff000000ff0000a000a000a000a000a000a000a000a0ff00ff0000000000ff00ff00000000cc00cc00cc00cc00cc00cc00cc00cca0000000a0000000a0000000a00000ff00ff00ff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3aa05
  | 6, 0, 0 => 0x1deb06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc73879c3cf3686ec376ff83f81fc0f060068034fffc001fff0003777bbbc000000000ffffffe0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe73af9d7cf769eecf76ffc3fa9fd4f661ae8d74fffe557fff59bf777bbbc641aa8d54fffffff2aba
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 7 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 7 := S_119.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(21, 53), (21, 85), (24, 88), (25, 89), (28, 92), (29, 61), (29, 93), (37, 53), (44, 108), (45, 61), (45, 109), (49, 53), (52, 53), (56, 120), (57, 61), (57, 121), (60, 61), (60, 124), (69, 85), (72, 88), (73, 89), (76, 92), (76, 108), (77, 93), (77, 109), (80, 88), (81, 85), (81, 89), (84, 85), (84, 92), (100, 108), (101, 109), (101, 117), (104, 108), (104, 120), (105, 109), (105, 121), (112, 120), (113, 117), (113, 121), (116, 117), (116, 124)]
def r1sG : List Nat := [21, 21, 24, 25, 28, 29, 29, 37, 44, 45, 45, 49, 52, 56, 57, 57, 60, 60, 69, 72, 73, 76, 76, 77, 77, 80, 81, 81, 84, 84, 100, 101, 101, 104, 104, 105, 105, 112, 113, 113, 116, 116]
def r2sG : List Nat := [53, 85, 88, 89, 92, 61, 93, 53, 108, 61, 109, 53, 53, 120, 61, 121, 61, 124, 85, 88, 89, 92, 108, 93, 109, 88, 85, 89, 85, 92, 108, 109, 117, 108, 120, 109, 121, 120, 117, 121, 117, 124]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [124577228010840, 124370327787605]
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
  | 0, 0 => 0xfff000ffe03e03e03f87f07807ef9df301f1e717f336636533baffffffc0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff050ffe87f53ebffaffafbafef9df34bf5e75ff376676577baffffffea55e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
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

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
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

namespace S_127
def pairsG : List (Nat × Nat) := [(21, 53), (21, 85), (23, 55), (23, 87), (24, 88), (25, 89), (26, 90), (27, 91), (28, 92), (29, 61), (29, 93), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (37, 53), (38, 102), (39, 55), (39, 103), (42, 106), (43, 107), (44, 108), (45, 61), (45, 109), (46, 110), (47, 63), (47, 111), (49, 53), (50, 114), (51, 55), (51, 115), (52, 53), (54, 55), (54, 118), (56, 120), (57, 61), (57, 121), (58, 122), (59, 63), (59, 123), (60, 61), (60, 124), (62, 63), (62, 126), (66, 98), (67, 99), (69, 85), (70, 102), (71, 87), (71, 103), (72, 88), (73, 89), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 88), (81, 85), (81, 89), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 85), (84, 92), (86, 87), (86, 94), (86, 118), (96, 98), (97, 99), (100, 102), (100, 108), (101, 103), (101, 109), (101, 117), (104, 106), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121), (112, 114), (112, 120), (113, 115), (113, 117), (113, 121), (116, 117), (116, 118), (116, 124)]
def r1sG : List Nat := [21, 21, 23, 23, 24, 25, 26, 27, 28, 29, 29, 30, 31, 31, 34, 35, 37, 38, 39, 39, 42, 43, 44, 45, 45, 46, 47, 47, 49, 50, 51, 51, 52, 54, 54, 56, 57, 57, 58, 59, 59, 60, 60, 62, 62, 66, 67, 69, 70, 71, 71, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 81, 82, 82, 83, 83, 83, 84, 84, 86, 86, 86, 96, 97, 100, 100, 101, 101, 101, 104, 104, 104, 105, 105, 105, 112, 112, 113, 113, 113, 116, 116, 116]
def r2sG : List Nat := [53, 85, 55, 87, 88, 89, 90, 91, 92, 61, 93, 94, 63, 95, 98, 99, 53, 102, 55, 103, 106, 107, 108, 61, 109, 110, 63, 111, 53, 114, 55, 115, 53, 55, 118, 120, 61, 121, 122, 63, 123, 61, 124, 63, 126, 98, 99, 85, 102, 87, 103, 88, 89, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 88, 85, 89, 90, 114, 87, 91, 115, 85, 92, 87, 94, 118, 98, 99, 102, 108, 103, 109, 117, 106, 108, 120, 107, 109, 121, 114, 120, 115, 117, 121, 117, 118, 124]
def mpG : Nat := 0x7ffffffffffffffffffffffff
def pool6G : List Nat := [51811522991413, 115884411934828, 94692187658325, 111391375775852, 86028720748386, 94894709093720, 56175275369013, 115702916014680, 94692187660885, 115651577733740, 87063805646956, 124577228019032, 65074818209845, 65005729043765, 68304313344565, 82717570381144, 127677536491605, 111391372826732, 62798115070517, 82648581354850]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 10
  | 6 => 324
  | 7 => 2067
  | 8 => 1281
  | 9 => 62
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9462e520
  | 5, 0 => 0xdf541981db687886cbfa1ff6b4e8f7c4b4959f0ba464eeac72bdfbbf403d046d3dfba32609397a93
  | 6, 0 => 0x30d6b87e307319523055b3d32fd2c42a2c0753bf2b3181532a164d3b29bf8d372964e0a22841108f27c6d43d26efbd1526abcacb23f29d85232f8d6f2301648c21fe232b217e88a6213364c4202af72b1f8e1c2a1e83de8b1d09404e1c8a112e1c56b9c51b4fce381b3450d21a8415d71a17f572194644c4192774d71857b39917f6bf5a160f0f0514ebf925145363bd1414e1fd13de1fc91376156a12f62ab6128599be123f87e111cc76e70f16fb550ec867210e387ba30dfdc9e40db140450a3af7420a2f024c0a2e653609d210e409a901a9077eb0bd064c99bf0549c06c04c01f6e047c4d10042a530e03eb20ac0239c64c01c6b55201b1e652003fdc58
  | 6, 1 => 0x64c3ecc264b988cb62c83cfa62a19f61628b6c5f61f71ba2601bba915ebfd3ea5e0cd01e5d3febd55c3452305ab6fbef5a25e7a759bba87a5960bc74594311d4591270ca58e49152575830ea56654e8f55cec6bd5482fe1f546cde84543f391b542aaef4536974c05358c5e15341ad4c52c64fe6527015a7524dd56951c871dc51a655f94f8a455f4e41ef6b4dfdacb24d94b7174b59e4574b1c49144ac5dae74a219f004942f63647f1fac7473dd5be46d9b8fa442b01ba428f87b541f8eb4d40de287b406b17813f5d9a9a3e1a4fa43c7165e53b96a0e83ac8140938a90aee388505fe386e5ce637e1ea7f3701c3713651b677364602ee3603aac23101187d
  | 6, 2 => 0x954b3926944bd42e93f41c9e935434de93440e63918796dd916266698f4d95ea8f3d1d678cf978fa8cdb9e198c9b60248b72df238a3b499b89997383890e09fe88ecd787877d0acd874ac22a87231ddf8666e3e18639bfd785e0620785008526849a4243815e9d158141153a812efffb808fc40d7f54d1e87ebb9ab77e6a995c7c09eaf27bea158a7a9fdb9879c0850c799b9cfb78e1058f789afcba786cfc717795e54976b1a9d8766ab7a9756cf2637542c8a7750b3c0074379e5873c9cf5c72eeee727009635a6fcb39f66f0f2d486daf68826d5f33506c881c286a7c5df8692f0fda6828c9f567f8347e67d056d06747b99c65f1f03f65dbb6056528b081
  | 6, 3 => 0xc1a24a05c11ed75ac10f0bb2c0639b32c001035dbfb5557cbf5f408abf446e33bf191d62be7b06cfbe67bfb3bdaf3020bbdce0babb02db3fbabd3c41bab99043ba1a5619b9f81189b96108cfb9578a06b913c502b7ede1d0b7c5bba4b744a18eb717f047b6db1f9ab5ced8b5b5c54178b4c9d476b4a78c5bb3d276a7b37d4853b36cc8c7b2d23899b2b15729b21a17efb1c02771aebf6d90adf4fb33ace35cf5ace018afaac10f94aab85cb7aa31165aa7659d22a6dae61fa5f0061ca53d4025a237b807a169a27da15e10c4a1040185a0d1dff09ff08aee9f0c2c4f9f04ac6d9cf014799c2076fd9bda2ff19bd9d0d69aa0f1cd99f1b98999c5c62c984294fa
  | 6, 4 => 0xfc74ac1afb472eaafa9a7e07fa900457fa830bc2fa701782fa526e1ef74b0d6af5d78a13f490ecd5f190c2a8f122a658f0899abbf086fea5ef56230dedc9197eeca7cf44eafa1b21e951df5be8dffbfae759b557e7241ca0e704dad0e6c9c847e53f7f2fe50f84ace508611de37cbdfbe34217c4e2ec9797df4548b4dded45f3dd418858d887cbf1d5fb5bb2d539bd9ad4e681fbd4475166d37b79b5d314e09fd233bf37d12d9927d12d4ba0d0bda003d082643acf292edbcdddb657cdbc9594ccb01326cc03c6bfcb78c11acab31ab1ca66455bc8a01c90c716940cc6f079e7c6df0765c57362dbc4eb0150c405e489c34f7e96c31dc0d4c2bb3fd3c1e5bfec
  | 6, 5 => 0xffd28a94fed3f6a6fce944a9fc8ff7db
  | 7, 0 => 0x7778738076ca8b507689f950752c675074f5184073ebfe6072f7f9a072b8fbc06e6a5af06cb4f9006702c4b065e6867061fa530060a6a3f05f3e1be05d95f5205b0d54a0562d82e053fd1390538722e05315133052b320004c274a204bc7839045ad59204597f0c0453a716044817e304242b5d0414915903d1490503b66013039ca40c037872b203747a5c03652a72034829b80346024902e5a45102d6b59702c3a51a02af43b6029d95b7025be685023627df0218019b020acf8001e3fbdb01db182601d9bbc60139acb001261974010f314d010daddf00fe0bba00f0ae5d00e3454100ddacaa00bd337000bc689c008cadbf006bf312002bd69100026d3f
  | 7, 1 => 0xe672b940e4427690e41ea2f0e18e35e0e150fb00d9ee53c0d69f8b30d3721ed0d1898a10d16d6460cfb183d0cd5dd230cd582ae0c7edbca0c5b59e90c51f0e90c5044100c33e2950bfdea2f0bdd0f760bda75390b9faaee0b5267ab0b37ca880b0790860abe48610a9c659f0a91bd830a8910280a6e173a0a5779500a43a2c80a40403c0a3ba75e0a3b04730a35e04f0a16031a0a15f3e70a03363809ec861709e8b8d709a901a90998f67109928d3a098f4acd098c97f2097dd11a0975d7d209717e6809380fd4091783d6090bc3260901a06208ff05a5089a90f10891d3ec087b95a00854b334080ed280080d9ecc07f001d107c4f17b07b3f6a5077c0398
  | 7, 2 => 0x169ee8941677a17616672ff0166030cc165ad6cc165248d91641208d163044fe162304d015ff762c15e1007b158ea45c156458fb155cd01c1557faf4153e33c315325baa1515822c14e9bf2214a271321451c2091403919013db80c413cca60e138e4896137d159a134d365e1316358c130fd46b12c267c912ba189012a98643124a94ac12373fbc12344f22122445001217d2181216783e120d0f3e11a581a2115b86231129b4bb110d86001105c6a51104bc041101aadf10ffcc9c10e7060f10d7525610c2f5051067e67b1063ffc6101723260ffd77280fd0eae90fa26a3a0f4dab8f0f3ad1d20f352e630f3385cf0f1d5d6a0eda3acc0ec84efc0e6fa2b5
  | 7, 3 => 0x1e4bb9171e0615001df8bd821db97ebd1d9eec041d524b421d48f2521d30b6801d1a6fe91d1043301cf51ab41ceaccc41cd68fb91cd4e2461cbc460c1caf01861cadccc41c71e4881c70dd7c1c355ec21c1b4f211c0da5871bfc3ee21bf9dfd31bf5e1041be5404a1be51b771ba3207c1acadce91ac69b8f1aa030a61a91231c1a8ed1bd1a8af6b41a7a4d401a35a33b19fd9fed19edad7f19dea58d19a8d3dc19a37236195324bb193520121931313f19011df918adc9f5188bb0621874ded01815c0da17f731ec17f3691517e67a6017c43b9017aac0af179f56e017756428175e0d31175808f01720c06616ff47ca16fa6d0e16ebb48e16db87d516ac241d
  | 7, 4 => 0x250a137524b2ba8124a7126b249ed592245e3bae2457c973244f05732433e4f423f4142323e7ab3f23dc85f723dab2aa23daaaca23daa7b42398168023622185233fc4e7233bb589231f235d231151c22304fb0d22ee679722e70d3a22c1d5fb227764612273fc40226a3c47225358f322296db42220601b221f1fc421f97daf21dba33e21b89a8621af3d442174f911214ee9ae214a7dcd21330ddb211c5a1e2119934a20f3be7620e38a6120daacc320d44a1520c57e8d20b16fa020ae554020a9d5a32095c482208cfc25205b4efb2014f6c6200418631f5c86281f53d4e01f303c131f259a1e1f23474a1ed15e401ec5cdd51e8a09ba1e6bce7c1e61d337
  | 7, 5 => 0x2bf82b272bef5f272be875e42bbf38c12bb7946e2b895bc02b6264c42b4fb9e82b4a4e572b2ee6b12ae907422a9d14172a994cca2a8b64882a7f57d22a7509e22a6cafb52a6230c029f1fcab29e3487529da22e2296f9c58296f7d6829689b07293a71f929018c1128e7344628c747de28b48a2f28ab0abf28a985ec2891e9e22837ab342822d25f28124cda27eb5c7527c49a3a279dba68278b7ca52773b8db277030e427658a05274d159f274327e3270a080326bde4b626aad175268b5817267a268c265d76572650a4c82636069326089d152604191425c807b925ba031425b1b486259602d1258e4f99256d331d2559ce48254d36b025490c78252993fe
  | 7, 6 => 0x328181fc327e91ab327dfa05327a3587325fc7243204fa4d31e42914318250eb3164e7e83159cd5431469f1d30f8a76830ea050630e893b330c7cc3530c1874830be633530b6c09b307aa7fa3056d599301b1a1a2ffe65202fce003c2fc5a7dc2fbed9f72faa9d392fa77c282fa440a72f996bda2f9746aa2f81dc8a2f6d39432f4f3ae72f45eb3b2f3605002f2ce4cc2ee22eff2ea2529b2e8511de2e5e87332e51cea52e30869a2e17c79a2e06bcc32dfeff862df7d7e62dcef4e22dc2b55f2db8c1c32d9f33e42d9ef2452d81f9f62d62ead42d3aff422cf1b2a32cc663a72c9af34c2c8c0ea52c76e7bc2c5b9b5e2c5210522c46766c2c3c23272c0bc31d
  | 7, 7 => 0x3b56b80b3b338adf3b30234f3af7f12a3ac53c603ac3bfbf3abcb91e3aad92d93a6769953a6750383a1361173a12801f39f0b0df39c3ebeb399d3ed839799c453976f41c395d73d239529d453926d0fb39170b0e390a1faa390150a338e8bcf238460891381e1c90377e35a03757743e37235dc336e9b4de36c2c61036bc555f36b585e2369f1995366f70bd3652973f3649fda2362166ce35eb4f8235e429ae35d2ac593582d567352a871634fb3b3334f5a8ff34d458c734b1ebf234afc424349c32e3349b6d7c347febe233fed9d133e5cd2933dee00a33be657933af252d33a2557d336bcf10335a973e3350d63c3315346132f7a62632efd1de3293c93d
  | 7, 8 => 0x454df6fc450872be44c5664a44a83e8944a77520449cab7f448bf7ba446036eb4424224d43fe618743f9addb432281ad42e5da05428bfec1427f1bbf42652395425cbab8421dfd1941c9edef41af5a81419026f0417515c34164619d415573cd4128b85840a27009406ff8b6406732c94062af31405830e3403b100f40383abf3fea01423fe461e13faf4df33f66c3a93f61959f3f565a033f0ca2f23eca3a3f3ec2225c3e9706b43e5784fc3e43a00d3df1af803dbcd7213dab0aa53da1925e3d79f0be3d6d90453d6763583d536e2e3d3953f53d2e7dc53cabcc2d3c7aba583c2e3a943c1464d73bce382f3b8dcaae3b7ba0d23b772aa23b6cdcb23b614e5e
  | 7, 9 => 0x4e04f6154dd2f6ac4dcababa4d9dd3c94d5727714d51dbb64d3320ad4d00fea84cbfb1264cafc42b4ca055284c83a5fa4c68bc324c0a60d84bdc2bbb4bd606374bcddd2b4bbd0f304bbb928f4ba9c4c84b5bdbda4af7ca634af6c6034ad8304c4ac391134abd17144a80849f4a77870c4a716f1549dd75b74982a83a4974c047496638ed49632c64495d7fa14958754d494dc8ea493fe198493c1125492d7257491384b748eba98648d1af4748a6f85548a0f85a48a074f0485aadf048471d16483e998a470492d146ec3db946b7f8f4468b8dc14689f69e464570ed4634331746250cd24605893145d8022045cebaee45ae5f8e459acc524574402345553f88
  | 7, 10 => 0x55cf1240556ef3b35569db405566d9d9551bf51d5511d205550f26235506e36754f180ab5497707f54907275548979ee5471611c546c8100546b02085455a115544b5ee2542b245f53fe502253f4d42853da855c53b74a9a533f520a533d8a49532dee84532700b952e892b352a5646c528d876d5283bea7522f72ed5205269551fe637951f3d5ae51bceae651a655f9517d032a51326014511e7b255105728150ffbcde50a8957350833f635052a9ec50216f3b50163bdf50145d9c500371b34fee32ef4fe461ae4fc893494f9b58fd4f96f76b4f6ec1b74f56601e4f3dc68f4f3155844f1a640e4f0792e54ea913474e5e64c14e5062214e50438c4e265095
  | 7, 11 => 0x5c16ec3d5c09abb45bff5dc45bf9ce315bf685265bf3cfaa5beaa7ec5bd7019d5bcef71f5bc1c96e5bbb63e35bb5aa935bac8a5f5b5c63565b5bdba75b2f385c5b2b97465b21f82e5b0e71645b0364165af9d14a5ae63bb05acaf7bb5a9e3d925a5d4b9d5a50481d5a42c9925a3f1ea55a2c7f715a25d20559cac03a59b96e7759b50b9859ad5abb598bd12758ff5b2158bae34858369359582d2a595801c42a57d5f08357896fd057836091577cac4657725e56575a42055744d1d657105f8757070c4f56fefd6556d2ddef56c64e4356b5173b56b3e7e05676f0ec566cd1dc56650c99563011c75627727b5613d8ca5600458e55eca32755e5f96d55d15a34
  | 7, 12 => 0x647e4f74643c4cfc642b931f6418a93863d279b563a10d9563794d076348e7fa630d9695630aa44262eabe4862e1516562d1bbfe62ccf2c4621d10206214d4956213a72061dffa8f61d3d5a461c4ca0961ba7c1961b8fef3614187b86134f11b612176f4610e0eaf610723526101f15c60fd27c860da198d60b4ef9f6075527960633bfc602730d0601236de5ff81b615fe8db155fc5e48b5fc444005f7e12cc5f57bf115f19dd415f0aed525ef28c9d5ee1b02f5e849fe05e5e75555e542e935e2af37d5e240f755e0501665de5ef405dd449385db6c2415d448e255d3ff49d5d2738d75cc5affb5cbea7345c9213c65c8581a55c6f06355c5f2fc45c448330
  | 7, 13 => 0x6cb60a406c5355276c4f90426bf5dc346bdbbe3f6bc734426b9178b06b828e3b6b7f01cc6b7def1f6b71051d6b34f9f16b12ba756b03f0276af397156ac05b686a91573a6a5d6d8d6a5b11cf69840b4f6974e50a697306c76931d8966920167868f996fa68cf74db68afb5526889e07367f6d03567f50e0767be2113679e922067828600675cdf696754fd5867506bad6747ee2667429e446706b16a66f29e6166f00f7066e53e0866e2dce066c92d0466b227d966a7d9e9669225b2668c1d8966645d63662585336608295f65f834e665ed416b65c90ccd65a3f96a65a24d6f65a0717365758266656862856566451d65148ae764e7d4c564e4a61b64b2fce3
  | 7, 14 => 0x75b65fd375ae762f758fe13d758401bd7567283f755e06ef751f57d87513904c750cc31e74ffc07c74ae44da7484993f7480cfe87473effc743ee0ce73fad5ba73eb9fbf73728860735349eb7318b35072fb49e7729ec805725cb80172395a88722f1a60722e46e5720aae9771f0a601719cff2c7199e6aa719899b9713c407e70e818fb70dfdc7e70d40c7e70c409cc70bf0e7c70abd6ca708c04e07075e59c705a60a27050e303705096566fd68da76f7281f56f32ed236ed9ebf36eb8d1a76eb3f09e6eabb4126e93a4626e7d88a06e295eb96def1a866dd00a476dc9ac696dbdcfcb6da8ac896d82a8a26d5cf94d6cf2899a6cec92016ce793366cd6c860
  | 7, 15 => 0x7e1641fe7e09bf007e0913087ded75287ddf8e827dd0fff87dbea5f77d6c15fc7d58310d7d475ee27d3698b97d2177ed7cea26557c5e952b7c4de4f57bf5e21c7bf4613e7be6b32d7ba719f27b7453dc7b6994847b57b2a27b4e07a07b3f20127b3c6fc47b2df68d7b2246947b205a2c7b1716597ae2c92f7acfe91f7a939a467a8a32b67a804b167a7bde1f7a6cb7da7a665f637a1d795c79f31e18796a57c87956c48c794784407918179b7911f3f078e2703778ddd36878975718788830f1786ac26e785591a8784cd02877fcaf7477e914aa77cacf2077999653776d562d7755539a76ffd32076f2570576d780d676bc47ef7655c9c1760eb67b75e24ff7
  | 7, 16 => 0x865fd6458645f255860495ee85c8c0fd85af16cb85ad787d85ab29b385a16367859960f1858b455485325e86852758b684bc4f7e84b54a5f848f91948479f775847892e484648dad84629952846045eb84554d61844b1cbb8422344c840328a083fc51d983d55b4e83cb0ce183b1fbbd83af0ef983969ad58395fa128386b1e28338b34d8327345183134f6282af60f18286d9c88266625e82649a2082483f6781ab1ba0818ecbb68159c9f08146080f8142ead88114bdd580b0623380a4b7f080761e00806bd0108064937e8056f2547fa386e27f7740317f6643967f1ebabe7ebd748f7eb5b3787e89b94e7e71de757e5e499c7e36f1407e1cc0b37e1a41d1
  | 7, 17 => 0x8f561c6c8f4736618f212ce38f1c361b8f0e14ce8f0d1f5a8eec82708ec5d16a8eb24bdd8eac1c1c8e9183138e51afca8e4a8ecf8e446f9c8e0bc07a8deb1aab8de12f728da15e9c8d906a3a8d6196138d44168d8d32f1478d31ab898d2739828c4392808c384a368c1fe3e28b7973b78b7232308b54bdc88b4ec28a8af0edc38ac96ee18abe55c88a702b088a6c67b389a81592899abba3898c180c897e9e5c8973e9a48955c375890870db88f3d1a288b7e00c88895147885a80428850a225884e307c884a06e7882df2678822531b88177ad288146fd487ef607b87e6404787629a46875cc5a7875bae1686f5959186cc72ee86a57798868e90528687d549
  | 7, 18 => 0x98eee11398df513a98d5e95c98d142879886f9ef9876011e981c1dba98053683980233ce97e71a9d97e1972497be88cd97bb0c7997acbdb1979656a2975d36c297332a149727031897033c9d96ec295d96cabf2796c3850396b6da3896a2bc8f962e593b960ed42695c5ea9c95ac90399575994b953a251894b35c5a9441725a9430861d941778e493dbdd1893d1fa3b937bc7e493646bf093455bfa9334d6a19331cd6c9316363692f18f6992cbdb9a929ff4d2928f37499248a43491d10b0191c827d091a2186d9194307a91748ace9113a2ba9110daea910866ae90faa97290f6c0a690c20f4b90bc028e9099e2959079741d8ff2cada8ff1716e8f706273
  | 7, 19 => 0x9ef5815a9ee8402f9ed902429ec525f09ebf4db09e9ddfd89e9a6f8f9e937c8b9e5a14da9e57715f9e522e459e46e2ae9e2165459e176ecb9dede79d9d8f45409d693aad9d66ebda9d487c209d3b65509d1992669d0baa739cf785229cf576d99cf014799cda10aa9cbc98229cb6e0b29c975c789c8253ef9c797e4c9c663a479c5450049c542b6c9c1267809c115c8e9b7673659b69b2ca9b0e5f319aff38ec9afd2e339ae779929abd2e659a9a9c9d9a8f70539a8db0ae9a76712c9a74c3bf9a5a1d339a552cae9a3d755e9a383f6a9a1ae87b9a03611b99f0740999eba47299e8769b99d72d4099d39a8b99a96ef6993a6305991a769d990c42a49907b8ee
  | 7, 20 => 0xa6672961a6572f44a638dc61a610798ba5f12649a5ecd2b1a5df2d46a5d11986a5b70c88a5b5c75aa586cc79a56db6dba5131d6fa5112a3ca50f4bb4a4dd9dcda4d3afe8a4bc5e18a4b183f9a4a9a228a476667ba458f83ba454e127a44f2b4aa4291be7a41cfef3a3f671d0a3f43a8ba364ba00a30438a1a2d6218ba2d4b0bba2d128c4a29e7d11a249654ba23c6f93a20951b7a1d88848a1c4a359a1bba7cca1af4b50a150e0c8a14e09a6a144e972a13bc272a1237ddaa11191f4a0d1dff0a0c97d86a0ba5741a0aa0458a06b4552a04c9a8ca03607f4a022a53ea010f3e0a00950c0a00816c69fc25e919fa9bde39f73db939f4f3b7b9f2dd7079f1e6d98
  | 7, 21 => 0xadbefb81ada2c284ad8f2f48ad5ae6cdad49e388ad3a037dad3007c6acf5c393acc4bd5cacbd1471ac9d4b7eac65e7a8ac5bd2c7ac564c50ac52b293ac523555ac49ce91ac2c6002ac2a84c5ac2a7b54ac124d99abe451f8abb50135aba17a17ab98bd3aab8f73dfab3d6574ab15b541ab00c198aafa63baaab85cb7aa98bc22aa95e791aa9420a4aa5056b2aa331753aa1f6845aa1d5a1ca9e43a3ca9c70475a9c19100a9be5ca7a999d69aa9979555a940e727a93de178a92d13a9a8faef52a8b2df49a877353fa83c84e6a82e5aaba826bf85a80d0559a7df69cca7a52599a7a34756a7732e94a72a5d85a7012062a6d67604a6a46309a6971700a67de588
  | 7, 22 => 0xb71603e4b7103733b6a0808bb678c9cab6783b91b60e8ab9b5f18713b5f12616b5e91c9cb5a3bbd3b5a174f8b57b861fb574d8fab56e394bb56d9259b55bb435b5582c3eb50f3ebfb4b86120b4098ec8b3dd09e5b3cdf45bb3a1fe6eb3839ff3b33107d2b2df2d80b2de4f3db2a1d77eb2789a5bb2754e97b25f9167b2050e1db1d82ae6b1d6f7a8b1c24a7fb1bad7c1b17be717b14d5fabb134eff2b12b8a76b10fec96b0a26912b07ac4c7b03607c1b028fdf2b0164068afe89d7eafc067caafa095e0af95b2a8af7d8e39af7c2f46af6debc9af607fceaf2f0684af2ac814af18598aaf12edf9aedc33f9aec2a81dae996afaadf88a58adc0bf04adbfe1a6
  | 7, 23 => 0xc05b6139c047c27ec03691f8bfee87bcbfd37632bfd151e2bfb5d86fbf9f4a40bf96f89dbf83f7c1bf7ad17dbf6b8354bf6134c6bf5f408abf59e20bbf4c849dbef8f484bebb03bdbea2e00ebe4a9776be31eb63bdcde662bda6d551bd816734bd67066dbd4bc386bcf52ed7bcdc24c8bcaeb2babc72706dbbf0f2a6bbc864ccbbc5da1cbb8dba61bb8b5491bb08f23ebade83e6bace1b3bbac6341ebaa00935ba7e2584ba4e8a93ba449f12ba1a5619b9b809ecb9b1511cb99ec3b6b966b376b951b987b94cd0e8b9375b9fb9113bbdb9012b50b8e379ffb8d73c9cb8c3dad5b89cf869b89a4bd5b864182bb7ae08a2b7abe818b7a1f54db73af671b72dd4fd
  | 7, 24 => 0xc994b0ecc952a32ec945605bc91f10f5c8f6e72fc8c84686c8958e33c8677298c863d337c861f688c83e3575c825cba5c7adb006c7272ac9c716940cc6db6c58c6b7e4fdc671ebdfc647bb61c639b204c639282cc62dc337c61e73d1c5fefeb5c5ee990cc5ee5549c5c6048cc5ba0898c58e4a6ec56630fac55a2346c5464492c537b917c53386e3c5321e52c526a1a9c506b13dc4a27a40c4a1cf13c47e605ac45af3f8c4556c58c4552337c43be9b6c3dcfd5bc3d239f0c38904b7c35bdff7c3569fdbc2f6ce53c29cc184c292d9e1c1ef4465c1e6d52bc18604b2c1816788c16ce0f6c1609695c1322c55c0c99b53c0c41093c07bc497c0684832c05b82ab
  | 7, 25 => 0xd14c61b5d127e10ed11341d5d10a9143d0d19668d0ced0ddd0a8c17ad0942b99d06336b0d0590796d0328d07d02833bad008803ecfcce651cfa4cb5dcf407144cf1008b0cf007eb0cefcf6b9cec1974aceb9b6ddce98c8f3ce21b05ace143b7dcded8847cdd1fc9ccd97494dcd8b460ccd88a925cd7581b5cd679067cd46c8e9cd3d5fe9cd333cd1cd2dcdf1cd2b7e07ccf611f9ccf20270ccd5d24dccba9fc1ccb0237dccab5ddbcc9c318dcc8a0a4acc88d239cc478247cc3dd6abcc32499bcbea7d14cbce7f2ccbc0b069cb82671bcb7e32e3cb761153cb7526edcb582380cb3ef343cb214f4fcb03894ccadd409ecac3a190caaacbaaca9be243c9f7080b
  | 7, 26 => 0xd83290d5d8211faad8083958d7d4ee3dd7c9d0fdd7a57b10d79fc674d761f70dd74b9fccd72c8f8dd72631afd71006a7d70629ebd6e6c563d6e62819d6cf9d79d69e9c4fd69cffafd6711ffdd663dfcfd654ba97d64c5e49d633f60ad61ca357d600ba5dd5fe0f03d5c87293d5966211d5810646d5669d3bd4faffb6d4a27a0dd4740a49d460756dd4550fcad43ee6d4d42cda16d40d082cd3e8f60cd3dcceafd39c51fed382c7acd314e09fd2fc7aced2f06e18d2d081b0d2ca58bcd2bdc401d275bea4d271b2e9d260198fd25ed2d9d24ed1dcd240b5b8d234f3ead22c0c31d2270463d202a09cd1e7c978d1b788efd1b12bfdd181a991d17678aed153557b
  | 7, 27 => 0xe02ea024e021a401e01c9ac7dfd5d471dfc005fcdfb0ad65df7e4a35df75648adf358e02df32c877df2502f8deea97d0dedfcd84debad3e1de83f0e0de6f68a2de50faa1de0b3602de096a95dda7b50cdd9a92e1dd749ccbdd6ea5dadd455094dd3a5e15dd1950dedc9f5b07dc8abbcedc8733d7dc7605b3dc4ff650dc3ecb7bdc3e8f5edc203b73dc198727dc185a64dbef145fdbbbd8b2db8b9fa6db8828b0db424db0db2c0f0edb19108ddb126aabdb125583daf1cd85daeafa2fdae8fa02dac79d07daa84752da600f6bda208f12da1b93c2d9ec8cf9d9c529f5d9baf25ad969bdaed92f797bd8ca2c7fd8c97424d8c02ba6d8b3a6c1d8ab8c6dd866ca3b
  | 7, 28 => 0xe8a85c02e8975068e84fa8d4e835be74e825346ae7f9ecdfe7c77049e7bf7392e776ca17e776c717e73c13c8e6c04563e6b2ecbee676e192e668c321e65905a8e619fd63e603d098e603a465e5eb0704e5d3c32de5abbc3ae592816be575d4bfe4d3fea7e4d0d922e4cb9d88e4b6ccabe4b06ecde4a1cf69e485ba91e473c037e43dce63e42b15fce411372be3fe676ce3e840e8e3d9d697e3c85480e3b596d1e329c42fe323df01e2afb99de2a40986e2989782e29433f2e24d3f82e2443485e243d4c0e23a58aee20b14a5e1ed1569e1e899f6e1db59c8e1d7d1d1e13de105e123dac1e0f8803fe0d56411e0958d46e0867be9e05786c3e0466f40e032c682
  | 7, 29 => 0xefb97255efa14a5eef5f6388ef5ca711eefdf988ee8ec002ee6744aaee667abeee5c41c7ee4b3756ee10966dee0f2c2aee0badebedc280a3edbf1e98edb1d2a7ed853575ed828e9eed7f06a7ed4a3ecaed328da2ed279227ecfb6a2aecdbce4becc76811ecb0f16ceca7257eec953893ec8630b2ec84c87cec581153ec1a5c24ec1a55b1ec12e6bbec0c0acfebe9a055ebcdba36ebbf6fd7eba62559eba35667eb7388ebeb5b6847eb57e23beb477ce2eb31f22aeb10593eeaf91bcfeae39d92eae1bf4feab89a10ea86bbddea5ac554ea2c7e8aea27aeb4ea267ae4ea010cc7e9d2a346e9a35f3de96612c8e9310227e9000c28e8f15023e8bdf12de8b96856
  | 7, 30 => 0xf66241cdf6371d7cf5f49226f5ef30d3f5c805f0f5c63c0bf5c232b7f5ae9f7bf5a8419df5730216f523895df51533c6f4cad83af4c76597f4a87c20f494a606f494334ef48dc47df477ebd1f47418e3f469caf3f4628877f4264e6df4119e02f3e928d1f3b3e885f3667e36f3643e79f35e7998f3412ecff3324ae0f31cbe89f2f19ae5f2f00546f2eaf353f2d7cceaf2c98bc9f2c866d9f2a5904bf28e22a6f287ca2ff264f621f256d183f25253aef25056e8f22a66b7f1ee5b8bf1e5d68df1e4bf45f1cc1a80f16bc5caf16413b5f1116d86f0efa983f0eb88a8f0e13a7df0c94cbff0befecff0b3f493f0af8180f02e46a4efeb3a30efc495ccefc2b789
  | 7, 31 => 0xfd5a7d4ffd0886c5fcef2995fce4730cfcd3209dfca1b367fc792c06fc6db308fc6c8787fc6a6169fc67ec09fc5978d2fc29c4fafbb805a1fbb49742fbb3eaeffb9fd784fb7b65c8fb763187fb762a92fb48ea22fb44f4a7fb3c0fc5fb3a3182fb3647f0fb0291e7faa82b37faa06856fa98be21fa7ade33fa6d2ca9fa51a22ffa16eee0fa0eb0fff9ff19d6f9fde3c6f9a492cff94afaa9f905cab7f8cce7b9f8b84f4ff8b68fc1f8b10098f8aa079bf880d5c3f86e9ce7f85763bff8534844f84907b6f7c4f1aef7bc009cf7aedcd5f7ae3510f7a0f4e2f77d9447f778a92bf766e720f75ce064f75b0221f737c9bdf70f0a71f6cd4f05f6be1b59f6a6a6fd
  | 7, 32 => 0xffef333fffe836c7ffd52eb8ffd28a94ffc39132ffa51c9eff7013abff49b02fff0e5f39fed01455fe9888c1fe52d258fe3e28e3fde618fefdc36cfafdac0e7dfd9c6aa0fd94492dfd8d0b63
  | 8, 0 => 0xc7be21b0c773f860c61d3620c5d09e50c51f0e90c3965cf0bfe0a830b179fc80b0609310ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a39349c0a332f510a1fa6d609de22d109d68ccf09cffd8209c00ece09b19a3509362f25092d7b59090539cd08f35af2084ce464082f42f207db97c807c4f17b078c230207778738074f5184072f7f9a072b4421069910f8068a02260632ec6405dedabf05576b58053879fc04f8aa7204c063540449746d03c5ab7203b7b653039fa6b50373a7290335e21d030b9f2e02c61e3b029f3d0302211b0c0207384501dbcf08012c952501203cb5011ae94c00e34df100ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x1ab26ac11a8a871e1a69146e1a3c9bce1a017ca419d9378519cec22119adf713191da05119056fde18d249fc182316f117beeb92179e925316fa6d0e168f19c1166637bb165c071915ecdf7b15dc6f6415c9f8f4155cd01c1527ed7e1526407d14e4c638143b447a13ed5e2f13e213d413e03d4013d5d67113b9b2991398ef50137f559c13753dcd13741cbf136e7e0313172ba712afea601297dbf8127e0843120d0f3e1203cd3d12034bf411f2fca411aa665d11a74fbc1134d98b112dad7010cf47f7100673930fd78a7a0fc3b1df0f5b4b4d0f3ad1d20f0eb80d0ebf39420e5a47ce0e0815b50dcb36fc0dc84fe20dadfa5a0d8df5e50d82bce40d3268a6
  | 8, 2 => 0x2837ab34281f543527b71d742788a41f2770017726e916e926bb1858263c19f42629e4ba2617efd52603f20d25ece7b725b09a14258b0893254a64ef25050bbd24ebbc0224582c842433e4f4242898c82406283b23d66c0123771c9922e70d3a22a83ace227957f7224ab5592240676921fceae3216a7a5e213adaef211ed87820fe59dd20e76f1520d53b2f20d44a15209f67772073dbac20413c611f6c42e51f598dcd1f521a9e1f3737ef1f1de2f31ec5cdd51e1f0c7f1e0615001dedaf2f1d6cc1251d48f2521d29cf891cf51ab41cca14431cb620801c4f9d401c429a3b1bfa5e071bcad3701b7a5e6c1b5837d81b458e0c1b23c1681afe2ed51ac0a687
  | 8, 3 => 0x3517af4534fd8f9434fa3e9534f24128346eef693415ef49340a2dc333fa8a6f33dee00a33af252d3380ffa732f7a62632624d2e326090e2321af59831f62cad31e4c1ee31cd2cc231a90883316461b030f8a76830ef0df930be63352efa42272ee480802ecb0af82e8161812e5e87332e5ad0f42e4d59812de250752dc2dfc42dbc729b2d9c2f0a2d8fa4172d85324f2d5db3a82c75d4d22c54b4db2c07c3d52bef5f272b7606152b6276682b61d0852b1fd4852adb030f2a92cbe42a7f57d22a709c152a4383fa2a23fcd82a134ad929d9da5e29cf964b29c1469029bd37e2299e18fb298a64c92946da27292cd5a028e43b1e28d33cda28c93b4a28c7ba93
  | 8, 4 => 0x41579f7d4129e34b4123d2d441063c8740fbaa5140c7e70740bb7374404f1c0b404bf199403b100f400668273f6bf1183f565a033f3c68383f2f8ff33ef803273ea9d6383e95daab3e8e344a3e70b6583dd5d1c13db6d5af3d79f0be3d6e44253d64d1663d5b38783d09ae7a3ceb48163c5a87423c5548163bef7fd43b7a38d33b772aa23b6409d33b26574a3ad1ad2e3ac240543ab903833a93fdb63a5d6d8d3a4adc8f39def1f939d33962394fb8b4392c4c5d38e1339038b59803379bce5137839df3375cae673758d8c136c21e2336b8da2f36a4a3bc3674907336703f8936650291362d840b360b263135d682b235758c3a353ad8eb351f28e7351a71ab
  | 8, 5 => 0x4ee79c974eca5aec4ea4dd984d8b8bdc4d4d1ae64d1f0d0a4d0926484c976bcf4c3413564c197ce34beff0934bc1e32f4b8bd0864b7de2204ad6c4c94a80849f4a3e12424999d4f84982a83a4979bcf24974c04748c49ed048812873487a726248729a87485d335648262bfc47fa03ff47b97a1f47aa8650479eb2bf475dbbe84747e7a84729fcca4719203d467d24f34674aa7a466ebc01465f8381462e36a1460f732745f211654553225e455186bb454ab35b451c491b44fac76444cc331244bce07c44a1f9124464ac9d4424224d43ef3faf43cfec724328eb01431145a442a966054273a13c426ce2424210a9cf41bedf3841a7931141a5e610416b83fa
  | 8, 6 => 0x5b94ae005b642e405b4549cd5b104e755b03cc9f5b0107145abc8ed05a718fc25a659f515a3189ca5a2c7f715a126cd75a04d7e258afec95586cdc5d5843cc14582c6ced5709eed656fefd6556f6dacc56dea97556cab36256bc14ea5627727b55eec6f455cccda355b5695755b0691a55802c59555817c95531749d551bf51d54faa4b654e7127f54b439e85497707f547a381d5471611c53f2a6e153af9a6d53a138d5536d36bc53064a7252f4ce4052c7434052993f325288adbf528778155259d3f65214412e51e8ca4851b693ab5184b1505169f3c25146eedb50a5f51e50a4bc874fd860234fb656414f47666b4f3dc68f4f23b3f54f0792e54ef8d9b4
  | 8, 7 => 0x66a00faf668492776673a3f36633c4bb65b7cff065ac0cb865a3f96a65a07173658d4dec6589e6d0650d018564fe0ced64ea79b1648b31c7640b0b2163edca6b63ea43a363e0daa363794d07632cf89862fdb38362e4a82462e1516562c0d36d6256236e623d59bb61f8a7b861c4ca0961acaf4061aab76f619d587e61437d3a612176f4611f4c9560e2837260de9ed760800df6606bdc575ffebdc45fe8db155faa0f485f42f66a5f0aed525f0070025efc72495ee1b02f5ed814615ec4e5225e76f40d5e46c38d5e10b92b5df314645d9313835d2be6265d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c9213c65c4f4d0e5c09abb45be9bf4c5bd7019d
  | 8, 8 => 0x723112c2722f1a60716e180b712eded37124643071219ea570c409cc709f29e0709007b3706ee5426ffb47d66ffad12e6ff842d26fe72bac6fe334a96fdeeb236efb5b9c6ee24f846ecdba586ecbe70b6e9f6f316e6019a66def1a866deb298d6ddf9bf86ddf391b6dd00a476dc9ac696db13d6a6d7021b16ccba2d86c9dac1a6c7230226c6fb5386c53776b6c3fb0cc6c3b3fd86c2af9786c21c35c6c0355d96be59fe46bdfc9916bd100ab6bc50eb06ba28d866b6945db6aad1ab56aa615616a98c82a6a64da1869a020e96992b6f76990f250698745fb6905f1de68cac957689a8b93687be4eb686b79bd67fd978d67f6d03567c38335670c27f966a83bea
  | 8, 9 => 0x7e1a41d17df89e587ddf8e827dbe67387cd1c3137cc8d37b7c9d6db97c5139427c35fc257c29ac4f7bf5a68f7be7163e7be224367be06ce07ba151157b9511f57b71e4607b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47a915ed17a7d51517a72d5957a4a86af79eed83c79eac4a479d6d6de79925e63796de2c77947844078ddd36878bbf1df789c2ad678684b4e781bbe8877cb53567761408c7719b25a7703944876f5200b7656ba3b7610422375ae762f75a33844757c98e9757993917546e97a748f851c744b2fc67433b9e77432ac4a741e585273f2d57473effae773d6544573ce2ab673c806ee739aba4d72f0848b72b23c1772973ea3
  | 8, 10 => 0x896c6154891d8b73890870db88f3d1a288d9bf0888895147887fc3178836d17687eccaff878f7c00873ff224873e4523873abcfc873a781286ca8c4986b12f5d869920c386979b858679d8ee866a8faf863e8dca85f541f485e9baae85ac8cf985a5fba68552cf1785096e7584c7ef0684a4eb09848e733984833e2e847d64f5847427a684554d6184515c6283cb0ce1838f11738379858d8338b34d8335bccb82bdd06b82912c5381825f16817a4a498166b8128160916380f8674380bf2f2980761e008065600a805cdfa18059a2527fe33ba27fd0a08c7fc58d287f4e6f717f3218677f07cb617ee18e567eb1fcf27e66cd0b7e439ce07e29b6107e29734e
  | 8, 11 => 0x961097e395aafc0f9510fdda94f64d129462b9ff943c37c09430861d93ef512a936e5d7d92e0a5cc92b76c1d925f47ca92586433924c0e4492271bc392251e769222e770920cf37f916cbbed913ca0a890f3b9b090bff9e990bdf75290bb5efa904481bd903fd50c9016997d8fd5b8278fac9e2b8f7e85b78f7d2c1b8f0d1f5a8ebcff4e8e6174548e51afca8e446f9c8e2a5d028d9263128d8d8c8c8d7d2b808d7050208d6196138d4cfa1f8d217f1f8cf9d90f8cf5db518cbc55858ca08ee28c564a1f8bfe1f158bf9ac1f8bf8ef468bd5dd3d8b485b348b44b64e8b313f378af699a08af104c38abc432d8a80765f8a5c00318a59084f8a31c07589e55ab8
  | 8, 12 => 0xa22ad984a1f93924a1b7ccb9a1798e48a1227608a11191f4a0cdf1f5a0996627a08c4c90a0580e3aa01ea3699fe86e8d9fdffdca9f9d36f59f7083209f665d639ed6f20d9eb0b8559e937c8b9e7fde839e6b37349e57715f9e3da5289e2ebeaa9ddc40279db428559d99e6009d7dd3be9d74f3089d5b548d9d4346a79cc887c49c975c789c702a6a9c5450049b53d3019b2729919af4a6149ac5a49b9a74c3bf9a6434249a24df759a1ae87b99f3538199eba47299e605dd99d191d899a889eb9980045f99601a5b99563c299953801d98a02c33988a940b9856c76d980b9786973ed5bb971d1063971b78fa971576b396f806e596d0746a96bfd52d969dce76
  | 8, 13 => 0xae0204a9adeac070adb40031ada8e087ada2c284ad8f2f48ad5b52d7ad3efc7bad2b887facf5c393acd12ef0ac905a35ac857047ac0707d9ac040c56ac03c689ac004ad6aba938e9aba72f48ab8d39dcab623f55ab5143c1ab31a285ab24231eaaf8f363aae6729eaaab0016aa8f5ebaaa83b7faaa57ed2ba9dcb0daa9167427a8b166afa87d0737a854886da850758ba8249728a7d6ccb2a7b45779a7a52599a7a34756a787170ba7451c10a7325707a707e295a6ca2c42a6c36e48a69ea38aa641cd3da6132c8fa5e1048ba5b90342a5979a20a595d4a4a5131d6fa4bc5e18a46ebd41a443ceb6a4219285a3bc95ada3a5a005a31aba40a2dc573ea2856c09
  | 8, 14 => 0xbaf6b536ba84f501ba7e2584ba6412eaba5dd02cba193071ba0fad65ba0d321fb9b6b765b9a9397fb9797ea2b94a71c2b917cd8fb8c5c946b8c3dad5b8a6039ab89cf869b873dd03b7f3667ab787051bb777c4cfb7304f88b6e81122b6d8d75bb6c6f64cb6b9fdb8b6b87180b6ad522db68da774b6074455b5fea94eb5f3d32ab574d8fab54ee1f2b5416367b4bc9425b428e0a8b3a73663b398956eb38e477eb38388a0b36f1e86b3294770b2f97e81b2eae545b2c58594b288bb04b2840b19b2716118b270e6dfb1c7f7b8b1c03c6db1b9b89cb1b2272ab1835a13b12b8a76b0ba412eafe6373aafb0ccd5af18598aaedf1bd4aec60e88ae42d19aae13f666
  | 8, 15 => 0xc88e04d1c8056c20c78ef939c74fc98cc749d4ecc712a95cc6ff1725c6961c3bc665ab70c647bb61c5d12534c5b466f5c5abd254c57e8c6bc56e85b2c520b378c4fea445c4c3a943c4724e40c4068671c401c7bcc3de79fcc3c94e1ec3b48228c397ce49c3951c46c35c2706c31a71ffc2f82f95c292d9e1c2838668c25b793ec24a4dcbc24687fbc2054b3fc1c961a3c1c7c6d9c1a17268c1162fb5c0b1d38bc05ae385c01f313fbffa6377bf604b5fbf203be4bf043721beaa9bedbea0b357be91cc00be9151c1be46a967be447e4cbe3cff8dbe33af47be137c31bdadf2e6bd29a123bceb6dddbcb2b5c1bca76cc7bc61b383bc493651bc1bf5eebbe65413
  | 8, 16 => 0xd56a2110d5615f69d54d50f2d544fd3ed4faffb6d4f48d21d4e71ac7d4a43cbbd4950c5cd46d5c29d4555e61d4289873d4029aa7d3dcceafd3c2bc15d3770f2dd3360f72d3261dd9d303e22ad2ef6187d2ef3c3dd2e7ae7fd292fa8ed271b2e9d220727dd1bae1c4d170931fd134612bd0cad57cd0a58c92d0a04b2cd08ef8b3cfa4cb5dcf7e006acf539ec1cf3c511ccf2bfc21cee4c0d7ce21b05ace092ae1cdfdc547cd75390ecd3d5fe9cd12eb77ccf7257bccf611f9ccaea0ebcc498e70cbc2a3a1cb9ed109cb56f0a8cb4cccc0cb0bf4d2cb078035caff024acaea6e3dcacc134fcaada87dcaa8a944ca6f605dca247a61c9c2ec3ac95ae30ec93813c2
  | 8, 17 => 0xe3db6be9e2b31bb3e2699555e24d3f82e1daa23be18cd7c5e145aa89e11b01c6e079795be052c65fe04b7191e0183b01dffc3c88dff6d8e6dfdf8bdfdfdbee33df995cf2df7e4a35df752a01df632782df333469df3041e7deea97d0ded08536dec9a6b6de2301cdddcd7784ddcd5c28dd836026dd2676c2dcdb46dbdcae7700dbe4cf51dba8f6f6db9cc1d4db8f2f5ddb8dcdb0db22e5a3db1f1e4fdb1011a3dac79d07da67937eda4257a3da3e4308da3bba91d9ce1a0cd980a4dad95c10dbd92f797bd8bf007fd8a058a1d886ad6cd863f1f0d833a1aad7a55292d76b586dd7575791d744e4e4d7202886d70629ebd6d9413cd64c5e49d5a17579d56e1b5d
  | 8, 18 => 0xf1551f9cf110d2ecf0fd7c3cf0fa02bdf0cb414af0ca0198f0c94cbff09436cef08bbb4af07ed1b1f06e3af4f023cf4befced22eef8f5aa1ef602a22ef56e089ef463ff4eef680fbee9ef714ee43f5cfee40ed3bed4cb68cecdca221ec628b55ec49cb77ec02065cebbf6fd7eb9a0147eb6e52dfeb3a2a73ea6b2033ea5ac554ea52f08fe9c11186e9b0e5b2e98519f3e955a311e9310227e8975068e8509b6ce815afe5e7b46f4be7ab06f8e7a23e5ee7919837e7484ecae6dd75bfe6c9add1e6c5ad87e6b6c017e646e807e60659a2e5ca1755e5b9d19ce5b3348ae548998ee5439b84e4fa4eb6e4f1973be4ee52bee48b24f7e4491768e42de242e3e7eb29
  | 8, 19 => 0xff1600c5ff11ddb5fea82cddfe9888c1fe2600bafe1aa226fe02d276fde618fefdcbb131fdae81a5fcfd74c7fcd07d12fc959272fc6c8787fc481500fbd7cab9fbb805a1fbb7c077fba678c4fb8c9ad2fb7f6cb6fb443382fb12882dfaea3f8cfa3b72c5f891dd94f886cad6f8213c27f81e769cf7e6f7f4f7cc7253f7c4f1aef7965a78f7705476f6b1a46cf60a30a3f5fca222f5d284e5f589f083f50052a3f4ea3e47f4e5aef1f4d53b27f4afca68f4a87c20f43ab31cf3f7ad9df3b5d1abf39a63bcf2d80fa1f2d2750bf2cdd8a2f2becd6af2a3282df29d48ebf28e22a6f284aa95f27bd459f2721ab8f23707acf2301733f1b3c92ff1714c2bf1585dc2
  | 8, 20 => 0xffa59132
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92febbf6fd7e0183b01dec9a6b6ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35ac004ad6aa83b7faaa179779a31aba40a11191f49222e770904481bd85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f719d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff00000000000000000000f0f00000f0f00000f0f00000f0f00000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaff00ff00ff00ff00ff00ff00ff00ff00fffff0f0ffff0000f0f0f0f000000000cccccccc00000000cccccccc00000000a0a00000a0a00000a0a00000a0a00000ffffffffffffffff0000000000000000
  | 0, 1 => 0xfcfcfcfc00000000fcfcfcfc00000000ffff0000ffff0000ffff0000ffff0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaa0000aaaa0000aaaa0000aaaa0000ffffffff00000000ffffffff00000000ffccfcccff00f000ffccfcccff00f000f0f0f0f000000000f0f0f0f000000000
  | 0, 2 => 0xffffffffffff0000000000000000000000000000ffffffffffffffffffffffffffff0000ffff0000ffff000000000000ffa00000ffa00000ffa00000ffa00000fcccfcccfcccfcccfcccfcccfcccfcccff00f000ff000000ff00f000ff000000ccccccccccccccccccccccccccccccccffccffccff00ff00ffccffccff00ff00
  | 0, 3 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00cccccccccccccccccccccccc00000000cc33cc33cc33cc33cc33cc33cc33cc33ff00ff00ff00ff000000000000000000ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000ffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000
  | 0, 4 => 0xf000f000f000f000f000f000f000f00000000000ffffffff0000ffffffffffffffaa0000ffaa0000aaaa0000aaaa000033333333333333333333333333333333ffffffff00000000ffff0000000000000000000000000000ffffffffffffffffff000000ff000000ff000000ff000000f0f0f000f0f0f000f0f0f000f0f0f000
  | 0, 5 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000cccccccc00000000cccc000000000000fff00000fff00000fff00000fff00000cccccccccccccccc0000000000000000ffffffff00000000f0f0f0f000000000ff00ff00ff00ff00f000f000f000f000f0f0f0f0f0f0f0f0000000000000000000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 6 => 0xff00ff0000ff00ffff00ff0000ff00ffccccccccffffffff0000000000000000ff00f000ff00f000ff00f000ff00f000fffffcfc00000000fffffcfc00000000f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaa00000000a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0ff00fa00ff00fa00ff00fa00ff00fa00
  | 0, 7 => 0xfffff0f0fffff0f00000000000000000ff00f000ff00f0000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ffffffff00000000aaaaaaaa00000000cccccccc00000000000000000000000000000000ffffffff00000000fffffffffffff0f000000000fffff0f000000000
  | 0, 8 => 0xa0a0b0b0a0a0b0b0a0a0b0b0a0a0b0b0a0a0f0f0a0a0a0a0a0a0f0f0a0a0a0a0cccccccccccc0000cccccccccccc0000aaaaaaaa00000000aaaaaaaa00000000ffffffffaaaaaaaa00000000000000005f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5fffff0000ffff0000f0f00000f0f00000ccccccccccccccccc0c0c0c0c0c0c0c0
  | 0, 9 => 0xffff0000ffff0000aaaa000000000000aa55aa55aa55aa55aa55aa55aa55aa55fcfcfcfcfcfcfcfc0000000000000000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5fffff0f0ffff0000fffff0f0ffff0000ffffffff00000000aaaa0000000000000f0fffff0f0fffff0f0fffff0f0fffff55555555555555555555555555555555
  | 0, 10 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000ffff0000ffff0000ffff0000ffff0f0f0f0fffffffff0f0f0f0fffffffff0055ffff0055ffff5555ffff5555fffff0a0f000f0a0f000a0a00000a0a00000f0a0f000f0a0f000f0a0f000f0a0f0000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ffff0000ffff00000000ffff0000ffff
  | 0, 11 => 0xff00f000ff00f000f000f000f000f000fcccfcccccccccccfcccfcccccccccccffaaffaaffaaffaa0000000000000000ffa0ff00ffa0ff00a0a00000a0a00000ff00f000ff00f000ff000000ff00000033333333ffffffff33333333ffffffffffaa0000ffaa0000ffaa0000ffaa0000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f
  | 0, 12 => 0xffccffccffccffccffccffccffccffccaaaaaaaa55555555aaaaaaaa55555555aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00f00ff0fff00ff0fff00ff0fff00ff0fffa0a0f0a0a0a0f0a0a0a0f0a0a0a0f0a0ffccfcccffccfcccffccfcccffccfccc
  | 0, 13 => 0xffffffff00000000ffffffff0000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffffccccffff0000ffffccccffff0000a0a0f0f0a0a0f0f0a0a0a0a0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0cccccccc88888888cccccccc88888888ffa00000ffa00000a0a00000a0a00000ff00fc00ff00fc00ff00fc00ff00fc00
  | 0, 14 => 0xaaaa0000aaaa0000aaaa000000000000cccc3333cccc3333cccc3333cccc3333fcccfcccf000f000fcccfcccf000f000fcccfccc00000000fcccfccc00000000f0f0f0f0f0f00000f0f0f0f0f0f000005f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0ffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f00000f0f0f0f000000000
  | 0, 15 => 0xfffff000fffff000fffff000fffffff00ff00ff00ff00ff000000ff000000ffff0000ffff0000f0f0000000000000a0a0ffffa0a0ffffa0a0ffffa0a0ffff0000f0f00000f0f00000f0f00000f0f0cccccccccccccccccccc0000cccc0000aa00aa00aa00aa00aa00aa00aa00aa00ff00ff00ff0000000000000000000000
  | 1, 0 => 0xff00ff00ff00ff00aa00aa00aa00aa005555aaaa5555aaaa5555aaaa5555aaaafcfcfcfc00000000f0f0f0f000000000aaaaaaaaaaaaaaaa0000000000000000a0a0a000a0a0a000a0a0a000a0a0a000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555
  | 1, 1 => 0xffffffff00000000f0f0000000000000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffa0ff00ffa0ff00ffa0ff00ffa0ff00aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0cccccccccccc00000000000000000000fcccfcccfcccfccc000000000000000055555555aaaaaaaa55555555aaaaaaaa
  | 1, 2 => 0xf0f0fff0f0f0fff0f0f0fff0f0f0fffff00ff00ff00ff0000ff00ff00ff00ff0f5f0f5f0f5f0f5f5f5f5f5f5f5f5f5faaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a00000ffff0000ffffffffffffffffffff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f05a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5acccccccccccccccc3333333333333333
  | 1, 3 => 0xffccccccff000000ffccccccff000000999999999999999999999999999999990000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffffffffffffa8a8a8a8a0a0a0a0a8a8a8a8a0a0a0a0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8000000000000ffffffffffffffffffffffff0000ffff0000aaaa0000aaaa0000
  | 1, 4 => 0xcccccccc80808080cccccccc80808080fcccfcccfcccfcccf000f000f000f000fcccfcccfcccfcccccccccccccccccccfffffffff0f0f0f00000000000000000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ccccccccc0c0c0c0ccccccccc0c0c0c0cccccccc33333333cccccccc33333333f0f0f0f0f0f0f0f0f0f00000f0f00000
  | 1, 5 => 0x5555555555555555aaaaaaaaaaaaaaaa0f0ff0f00f0ff0f00f0ff0f00f0ff0f0aaaaaaaaaaaa0000aaaaaaaaaaaa0000ffffffff0000000000000000fffffffff0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0fffffcfcfffffcfc0000000000000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0faaa00000aaa00000aaa00000aaa00000
  | 1, 6 => 0xfafafafa00000000fafafafa00000000fc00fc00fc00fc00fc00fc00fc00fc000000ffff0000ffffffff0000ffff0000fefefefe00000000fefefefe00000000fcfcfcfcccccccccfcfcfcfccccccccc03030303ffffffff03030303ffffffffaaaaaaaaaaaaaaaaaaaa0000aaaa0000ff0000ffff0000ffff0000ffff0000ff
  | 1, 7 => 0xff00ff00ff00ff00a000a000a000a000fffffffffffffffff0f0f0f0f0f0f0f0aaaaaaaaaaaa8888aaaaaaaaaaaa8888ffffffffffffffffffffffff00000000ff80ff80ff80ff80ff80ff80ff80ff80555555555555ffff555555555555ffffaaaa5555aaaa5555aaaa5555aaaa555503330333033303330333033303330333
  | 1, 8 => 0xffffffffffffffffff00ff00ff00ff00ffffffffccccccccffffffffcccccccccccccccccccccccc8888888888888888ff00ff0000000000ff00ff0000000000ffffffffff00ff00ffffffffff00ff00ffccffcc00000000ffccffcc00000000ffff0000ffff0000ffff5555ffff5555aaaaa000aaaaa000aaaaa000aaaaa000
  | 1, 9 => 0xaaaaaaaaaaaaaaaaaaaa8888aaaa88880f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5fafafafafafafafafafafafafafafafaf33333333333333330000000000000000ff00ff00ff00ff00cc00cc0000000000afaf0000afaf0000afaf0000afaf00000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0affaaff00ffaaff00aaaa0000aaaa0000
  | 1, 10 => 0xfff0fff0fff0fff0fff0fff0fff0fff0ffffffffffffffffaaaaaaaaaaaaaaaadddddddddddddddddddddddddddddddd4444444444444444444444444444444433333333333333332222222222222222aaaaffffaaaaffffaaaaffffaaaaffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffff0f0fffff0f0fffff0f0fffff0f0
  | 1, 11 => 0xffffffffffffffffffff0000ffff0000aaaaaaaaafafafafaaaaaaaaafafafaf00ff00ff00ff00ff0000000000000000fffffffff0f0f0f0fffffffff0f0f0f05555ffff5555ffff5555ffff5555ffff33333333000000003333333300000000a0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaffffffff00000000ffffffff0000ffff
  | 1, 12 => 0xccccccccccccccccffffffffffffffff33333333333300003333333333330000ffff0000ffff0000a0a00000a0a00000f0f0f0f0f0f0f000f0f0f0f0f0f0f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee88888888888888888888888888888888ffffffffaaaaaaaaffffffff00000000ccccccccffffffffccccccccffffffff
  | 1, 13 => 0x55505550555055505550555055505550ccccccccffffccccccccccccffffccccccccccccccccccccccccccccfffffffffff00000fff00000f0f00000f0f00000ffffffffffff0000ffffffffffff0000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ccccccccccccccccffffffffccccccccaaaaaaaaffaaffaaaaaaaaaaffaaffaa
  | 1, 14 => 0xf0f00000f0f00000f0f00000f0fcccccccceeeeeeeecccccccceeeeeeeeececccccececccccececccccececcccc0f0f0f0f0f0f0f0fffffffffffffffff55550000555500005555000055550000ff00ff00ff00ff00ffccffccffccffccfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | 1, 15 => 0xff00ff00ff00ff00ffffffffffffffffaaaaaaaaaaaaaa00aaaaaaaaaaaaaa00f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0ffffffffffffffff000000000000fffff0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0aaaaaaaaa0a00000aaaaaaaaa0a00000ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffccffccff00ff000000000000000000
  | 2, 0 => 0xaaaaffaaaaaaffaaaaaaffaaaaaaffaa00ff00ff00ff00ffffffffffffffffff3333333333333333fffffffffffffffff0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c000ff00ff00ff00ff00aa00aa00aa00aa0f000f000f000f000f000f000f000f00ffaaff00ffaaff00ffaaff00ffaaff00aa000000aa000000aa000000aa000000
  | 2, 1 => 0xffffffcc00000000ffffffcc00000000ffffffff00000000a0a0a0a000000000fffffffff0f00000fffffffff0f00000f000f00000000000f000f00000000000ffffffffffffffffa0a0a0a0a0a0a0a0ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc0f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 2, 2 => 0xf000f000f000f0000000000000000000cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffaaaaffffaaaaffffaaaaffffaaaaf0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffff00ffffff00ffffff00ffffff00ffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0f
  | 2, 3 => 0xff00ff00ff00ff00cc00cc00cc00cc00fff0f0f0fff0f0f0fff0f0f0fff0f0f0cc00cc00cc00cc00cc00cc00cc00cc00ecececececececececececececececec80808080808080808080808080808080fffffffffffff0f00000000000000000ffffffff00000000ffffffff55555555cccccccccc00cc00cccccccccc00cc00
  | 2, 4 => 0xcccccccc0c0c0c0ccccccccc0c0c0c0ccccccccc88880000cccccccc88880000ffffffffaaaaaaaaffffffffaaaaaaaacccccccccccccccccc00cc00cc00cc00eeeecccceeeecccceeeecccceeeecccc88880000888800008888000088880000ff00ff00ff00ff000000ff000000ff00aaaa8888aaaa8888aaaa8888aaaa8888
  | 2, 5 => 0xf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0fffff0f0fffffefefefefefefefefefefefefefefefeffaaffaaffaaffaaffaaffaaffaaffaaccccccccffffffff00000000fffffffffffffffffffffffff0f00000f0f00000ffffffff00000000ffffff0000000000
  | 2, 6 => 0xf0f0f0f0f0f0f0f000000000fcfcfcfc00000000fcfcfcfcffa0ffa0ffa0ffa0a0a0a0a0a0a0a0a005050505050505050505050505050505fff0fff000000000fff0fff000000000aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0afafaaaaafafaaaaafafaaaaafafaaaacccccccccc00cc00cccccccc00000000
  | 2, 7 => 0x50505050505050505050505050505050f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e00f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaff00aa00ff00aa00ff00aa00ff00aa0055554444555544445555444455554444f0f0f0f0f0f0f0f0ffffffffffffffff
  | 2, 8 => 0xffff5555ffff5555ffff5555ffff55550f0f0f0f0f0f0f0f0f0f00000f0f0000aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaaaaa8888aaaa0000aaaa8888aaaa0000ffff0000ffff0000fff00000fff00000ccccccccddddddddccccccccddddddddffffffff0f0f0f0fffffffff0f0f0f0f
  | 2, 9 => 0xaaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0fafaf0f0fafaf0f0fafaf0f0fafaf0f01111111111111111111111111111111155555555505050505555555550505050aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0ffffffffffffffffaaaa0000aaaa0000cccccccccccccccc444444444444444433333333ffffffff0000000000000000
  | 2, 10 => 0xa8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a0ccccccccccccccccffffccccffffccccffccffccff00ff00cccccccc00000000000000000000000000ff00ff00ff00ffcccccccc00000000ffffffff0000000033333333333333333030303030303030ff00ffccff00ffccff00ffccff00ffcccccccccccccccccceeeeeeeeeeeeeeee
  | 2, 11 => 0xfff0ff00fff0ff00fff0ff00fff0ff000303030303030303030303030303030300005555000055550000555500005555a0a0a0a0a0a00000a0a0a0a0a0a00000f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0cccccccccccccccc8080808080808080fafafafafafafafafafafafafafafafaffffaaaaffff0000ffffaaaaffff0000
  | 2, 12 => 0xa0a0a0a0a0a0a0a000000000000000000000ffaa0000ffaa0000ffaa0000ffaaaaa0aa00aaa0aa00aaa0aa00aaa0aa0000333333003333330033333300333333ff00ff00ff00ff00fff0fff0fff0fff0a0a0a0a0a0a0a0a0a0a00000a0a00000fffff0f0fffff0f0ffff0000ffff0000aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0
  | 2, 13 => 0xff00f000ff00f000ff00f000ff00f0a8a8a0a0a8a8a0a0a8a8a0a0a8a8a0a0ffccccccffccccccff000000ff00000000000000ffffffff55555555ffffffffccccccccccccccccccccffffccccffff00550055005500555555555555555555aaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0ccccccccccccccccfcfcfcfcfcfcfcfc
  | 2, 14 => 0x55555555555555550000000000000000ffffaaaaffffaaaaffff0000ffff0000fffffcfcfffffcfcfffffcfcfffffcfcffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000afaf0f0fafaf0f0fafaf0f0fafaf0f0fff00ff00ff00ffffff00ff00ff00ffff0f0f0f0f0f0f00000f0f0f0f0f0f0000
  | 2, 15 => 0xffccffccffccffcc00000000000000005050f0f05050f0f05050f0f05050f0f0aaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0affff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaa88aaaaaa88aaaaaa88aaaaaa88cccccccc00000000ffffffffffffffffffffffffffffffff5555555555555555
  | 3, 0 => 0xffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccffa000a000a000a000a000a000a000a00000000000000000005555555555555555ffffffffffaaffaa0000000000000000ffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000
  | 3, 1 => 0xffccccccffccccccffccccccffccccccff00ff00ff00ff00ff55ff55ff55ff55ffff0000ffff0000ffff0000f0f00000aaaa8800aaaa8800aaaa8800aaaa8800cccc0000cccc0000cccc0000cccc000000003333000033330000333300003333f0f0f0f0a0a00000f0f0f0f0a0a00000ffff0000ffff0000fcfc0000fcfc0000
  | 3, 2 => 0x55557777555577775555777755557777ff00ff00ff00ff00ffffff00ffffff00aaaaaaaaaaaa0000aaaaaaaa000000005f5f00005f5f00005f5f00005f5f0000ffee0000ffee0000ffee0000ffee0000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffff8888ffff8888ffff8888ffff8888a0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa
  | 3, 3 => 0xffff0000ffff0000aaaa0000aaaaa0a08080a0a08080a0a08080a0a08080ffff0000ffff0000ffff0000cccc0000afafafafafafafafaaaaaaaaaaaaaaaaffffffffffff0000ffffffff00000000aaaaafafaaaaafafaaaaafafaaaaafafcccccccc0000cccccccccccc0000ccccfffc0000fffc0000fffc0000fffc0000
  | 3, 4 => 0xffff0055ffff0055ffff0055ffff0055000000000000000033333333333333330033003300ff00ff0033003300ff00ffffeeffee00000000ffeeffee00000000ffffffff55555555ffffffff555555555555555500000000555555550000000000000000ffffffff00000000aaaaaaaaccccccccffffffffffffffffffffffff
  | 3, 5 => 0xff000000ff000000ff000000ff00fffffafafffffafafffffafafffffafaaaaaaaaaa0a0a0a0aaaaaaaa00000000ff55ff55ff55ff555555555555555555f5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0aaaaaaaaaaaaaaaaaaaaaaaa88888888f0f0f0f0f0f00000f0f00000f0f00000aaaa8888aaaa8888aaaa0000aaaa0000
  | 3, 6 => 0xffffffff03030303ffffffff03030303a8a80000a8a80000a8a80000a8a80000f0f0f0f0f0f0f0f0a0a00000a0a00000aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0ff00ff00ff00ff00ffaaffaaffaaffaafffff000fffff000fffff000fffff000f0f0f000f0f00000f0f0f000f0f0000055555555555555555f5f5f5f5f5f5f5f
  | 3, 7 => 0xcccccccc000000008888888800000000afafafafaaaaaaaaafafafafaaaaaaaaffffccccffffccccffffccccffffccccff55ff55ff55ff55ff55ff55ff55ff5555005500550055005500550055005500f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffa0a0a0a0ffffffffa0a0a0a0
  | 3, 8 => 0xff00ffffff00ffffff00ffffff00fffffafafafafafafafa00000000000000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0aaaaaaaaaaaaaaaaaaaaa000000000000f0f0f0f0f0f0f0f0f0f0f000f0f0f000ffcc0000ffcc0000ffcc0000ffcc0000ffff0000ffff0000ffffffffffffffff50500000505000005050000050500000
  | 3, 9 => 0xaaaaa0a0aaaaa0a0aaaa0000aaaa0000ff00ff00ff00ff000f000f000f000f00f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0fffffffffffffffff0f0f0f000000000ffff0000ffff0000ffff0000ff0000000055ffff0055ffff0055ffff0055ffffccccccccccccccccccffccffccffccffffffffffffffffffcccccccccccccccc
  | 3, 10 => 0xfcfcfcfcfcfcfcfcccccccccccccccccf0f0f000f0f0f000f0f00000f0f00000aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f00fffffffff0f0f0f0ffffffff00000000aaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000ffffffffcccccccccccccccc00000000cccccccc
  | 3, 11 => 0xf0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a033333333333333333333000033330000fa00fa00fa00fa00fa00fa00fa00fa00f0f0f0f0f000f000f0f0f0f0f000f000ffffffff00000000ffffaaaa00000000a0a0a0a000000000a0a0a0a000000000ffffff00ffffff00000000000000000055555555555500005555555555550000
  | 3, 12 => 0xffffff0000000000ffffff0000000000ff00ff00ff00ff00ffffffffff00ff00aaaaaa00aaaaaa00aaaa0000aaaa0000555555555f5f5f5f555555555f5f5f5f333333333333333333003300330033000000fff00000fff00000fff00000fff05f5fffff5f5fffff5f5fffff5f5fffff0000ffff0000ffff5555ffff5555ffff
  | 3, 13 => 0xa0a0a0a0a0a0a0a0a0a0a0a000000000ccccccccfcfcfcfcccccccccfcfcfcfcffcccccc00000000ffcccccc00000000f0f0f0f0f0f0f0f0f0f0f0f0f000f000ff00ff00ff00ff00ff33ff33ff33ff33f0f0f0f0fffffffff0f0f0f0ffffffffaaaa8080aaaa8080aaaa8080aaaa8080fafafafafafafafaaaaaaaaaaaaaaaaa
  | 3, 14 => 0xffffffff0f0f0f0fffffffff00000000f0f0f0f000000000f0f0f0f0ffffffffffffaaaa000000000000000030303030303030303030303030303030aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8ffffffccffffffcc00000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0000000000000000ffff0000ffff0000
  | 3, 15 => 0xffff0000ffff0000ffff0f0fffff0f0fa8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a0f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0aaafaaafaaafaaafaaafaaafaaafaaafaaaaa0a0aaaa0000aaaaa0a0aaaa0000f0f0f0fff0f0f0fff0f0f0fff0f0f0ffcccccccccccccccc8888000088880000ffffffffffff0000ffff0000ffff0000
  | 4, 0 => 0xf0f0f0f000000000f0f0f0faaaa0000aaaa0000aaaaaaaaaaaaaaaa55555555555555555555ffff5555fffff0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffff0000ffff0000ffaa0000ffaa0000cccccccc00000000c0c0c0c000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00
  | 4, 1 => 0xffffffffaaaa0000ffffffffaaaa0000f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f50000ffff0000ffff0000000000000000ffff0000ffff0000eeee0000eeee0000f0f0f0f00000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0ffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff
  | 4, 2 => 0xfffffffffff0fff00000000000000000ffeeffeeffeeffee00000000000000000f0f0f0f0f0f0f0f0000000000000000aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8fffa0000fffa0000fffa0000fffa0000fafafafafafafafaf0f0f0f0f0f0f0f0ffff0f0fffff0f0fffff0f0fffff0f0fcccccccc00000000cccccccccccccccc
  | 4, 3 => 0xfff0fff0fff0fff00000000000000000ff00ff00ff00ff0000000000ff00ff00aaaaffffaaaaffffaaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0f0f0fffff0f0fffffaaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaa33333333330033003333333333003300a8a88888a8a88888a8a88888a8a88888
  | 4, 4 => 0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeccffccff00ff00ffccffccff00ff00ff00000000ffffffff00000000f0f0f0f0aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0555555ff555555ff555555ff555555ff55555f5f55555f5f55555f5f55555f5f00330033003300330033003300330033aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0
  | 4, 5 => 0xf0f0f0f0fff0fff0f0f0f0f0fff0fff0aaaa0000a0a00000aaaa0000a0a000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f00000f0f00000f0f00000f0f0000aaaafafaaaaafafaaaaafafaaaaafafaffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffff00000000fffff0f000000000eecccccceecccccceecccccceecccccc
  | 4, 6 => 0xfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffff000fffff000fffff000fffff000fffaaaaaaffaaaaaaffaaaaaaffaaaaaafaf0faf0faf0faf0faf0faf0faf0faf0ffaaffaa00000000ffaaffaa00000000fffcfffc00000000fffcfffc00000000cccccccccfcfcfcfcccccccccfcfcfcfffffaa00ffffaa00ffffaa00ffffaa00
  | 4, 7 => 0x55555555555555555050505050505050ccccccccccccccccffccffccffccffccafaaafaaafaaafaaafaaafaaafaaafaa000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff00000000000000000000ffff0000ffff0000f0f00000f0f0aaaaffffaaaaaaaaaaaaffffaaaaaaaa
  | 4, 8 => 0xaaaa0000aaaa0000aaaa0000aaaa00000000555555550000000055555555ffffffff00000000eeeeeeee00000000ccccccccccccccccddddddddddddddddaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee555555555555555555555555ffffffff3333333300000000ffffffff00000000ffff0000ffff0000cccc0000cccc0000
  | 4, 9 => 0x55555555ffffffff55555555fffffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff00000000ffffcccc000000000000000000000000ff00ff00ff00ff00ccccccccffffffffccccccccccccccccff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000cccccccccccccccccccccfcfcfcfcfcfcfcf
  | 4, 10 => 0xaaaaaaaaaaaa0000aaaa0000aaaa0000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0fffffffff0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00ff00ffffffffaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0ffffccccffffcccc0000000000000000ffffffff00000000fafafafa00000000ffffffff00000000ffaaffaa00000000
  | 4, 11 => 0xaaaa000000000000aaaa000000000000aaaa0000aaaaaaaaaaaa0000aaaaaaaa00000000cccccccc00000000ccccccccffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000f0f0f0f0f0f0f0f0a0a0a0a000000000000f000f000f000f000f000f000f000f
  | 4, 12 => 0xf5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5ffccccccffcccccc0000000000000000ff0fff0fff0fff0fff0fff0fff0fff0ff0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff0fff0fff0fff0f55555555555555555555555500000000aaaaaa00aaaa0000aaaaaa00aaaa00000f0f0f0f000000000f0f0f0f00000000
  | 4, 13 => 0xfffcfffcfffcfffc0000000000000000ffffffffffffff00000000000000000000ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccfffff0f0f0f0a0a0a0a0f0f0f0f000000000ffffffffffffffffaaaaaaaa00000000ffffffff00000000ffffffff0f0f0f0ff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0
  | 4, 14 => 0xff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0fafafffffafafffffafafffffafaffffffafafafaaaaaaaaafafafafaaaaaaaaaaaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a000ff00ff00ff00ff00cc00cc00cc00cc33333333222222223333333322222222ff00ff00ff00ff005500550055005500
  | 4, 15 => 0xf0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0f0f0000000000000aaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0ffff5454545454545454545454545454545433333333333333333333333300000000aaaaaaaaaaaaaaaaaaaaaaaaaa00aa00
  | 5, 0 => 0xaaaaaaaaaaaaaaaaafafafafafafafaf0000000000ff00ff0000000000ff00ffffff0000ff000000ffff0000ff000000abababababababababababababababab555f555f555f555f555f555f555f555f000000003333333300000000333333330000000000000000cccccccccccccccc5555555555555555ffffffffffffffff
  | 5, 1 => 0xffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000fafafafaf0f0f0f0fafafafaf0f0f0f0ffffaaaaffffaaaa00000000000000000f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5fffff0000ffff0000ff000000ff0000000000ffff0000ffff0f0fffff0f0fffff00000000000000000000ffff0000ffff
  | 5, 2 => 0xf0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5aaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a80055005500550055005500550055005533333333000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ffffffffffffcccc0000000000000000ffff0000ffff0000fafa0000fafa0000aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0
  | 5, 3 => 0xcccccccccccccccc0c0c0c0c0c0c0c0caaaa0000aaaa000000000000000000000000000000000000ffffffffffff0000faaafaaafaaafaaafaaafaaafaaafaaacccccccc44444444cccccccc44444444f0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8eeeeeeeeeeeeeeee0000000000000000
  | 5, 4 => 0x55555500555555005555550055555500f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ffffffffffffffff0f0f0f0f0f0f0f0f33333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00aaaa0000aaaa0000a0a00000a0a0000057575757575757575757575757575757
  | 5, 5 => 0xffff000000000000ffffecccecccecccecccecccecccecccecccf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a055555555555555555555000055550000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5aaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a0aaaaaaaaaaaaaaaaa0a0a0a000000000
  | 5, 6 => 0xff00ff00ff00ff00f000f000f000f0ffffffffffffffff0000ffff0000ffffaaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8ff00ff00ff00ff00aa000000aa000000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbbccccccccffccffccccccccccffccffcc
  | 5, 7 => 0xff00ff0000000000ff00ff00000000ffffffff00000000ff00ff0000000000ffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeecceecceecceecceecceecceecceeccaaaaaaaaaaaaaaaa888888888888888800aa00aa00aa00aa00aa00aa00aa00aaaaaaaaaaaaaaaaaaa0a00000a0a00000
  | 5, 8 => 0xf0f0000000000000f0f0000000000000ffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffcccccccc00000000fffcfffcfffcfffcfffcfffcfffcfffceeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaae0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0eeeeeeee00000000eeeeeeee00000000
  | 5, 9 => 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffccccffffccccccccccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000ffffffffffffffffc0c0c0c0c0c0c0c0aaaaaaaa88888888aaaaaaaa88888888f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffffffff000000ffffffffff000000ffffffffcccccccccccccccccccccccc
  | 5, 10 => 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0aaaaaaaaaaaaaaaaaa00aa00aa00aa00eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffffccccccccffffffff00000000ffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffcccccccccccc
  | 5, 11 => 0xeeee0000eeee0000eeee0000eeee0000ffffffffffccffccffffffffffccffcc22222222222222222222222222222222fffffffffff0fff0fffffffffff0fff033330000333300003333000033330000fff0fff0fff0fff0ff00ff00ff00ff00ffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffee
  | 5, 12 => 0xffffffffffffffffff000000ff000000ffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffccffccffccffccff00ff00ff00ff00ffffffffaa00aa00ffffffffaa00aa00fffffffffffffffffafafafafafafafa
  | 5, 13 => 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ff88ff88ff88ff88ff88ff88ff88ff88ffffffffffffccccffffffffffffccccffffff00ffffff00ff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff0000cccc0000ffff0000cccc0000ffffffffff00ff000000000000000000
  | 5, 14 => 0xffffffffffffffffffaaffaaffaaffaaffffffffffffffffcccc0000cccc0000ffffffffff00ff00ffffffff00000000fcfcccccfcfcccccfcfcccccfcfcccccffaaffaaaaaaaaaaffaaffaaaaaaaaaaffffaaaa00000000ffffaaaa0000000000ff000000ff000000ff000000ff0000aaaaaaaa000000000000000000000000
  | 5, 15 => 0xaa88aa88aa88aa88aa88aa88aa88aa88ffffcccc00000000ffffcccc00000000ffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfcfafa0000fafa0000fafa0000fafa0000ffffffffffaaffaaffffffffffaaffaaffffffff00000000cccccccc00000000fffffffffafafafafffffffffafafafa
  | 6, 0 => 0xfffffffff000f000fffffffff000f000ffff0000aaaa0000ffff0000aaaa0000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaaffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffffccccffffcccc00f000f000f000f000f000f000f000f0
  | 6, 1 => 0xfffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00ffaaffaaffaaffaaff00ff00ff00ff00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffff00ffffff00ffff0000ffff0000
  | 6, 2 => 0xffffff00ff00ff00ffffff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00eeeeeeeecccccccceeeeeeeeccccccccfff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffffffffffffaa00aa00aa00aa00ffffffffffffffff8888888888888888ffff0000000000000000000000000000ffffffffffffffffcc00cc00cc00cc00
  | 6, 3 => 0xfffffffffcfcfcfcfffffffffcfcfcfcffff0000f0f00000ffff0000f0f00000fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeeffffcc00ffffcc00ffffcc00ffffcc00fffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00
  | 6, 4 => 0xffffffffc0c0c0c0ffffffffc0c0c0c0eeeeeeeeeeeeeeeeccccccccccccccccfffafffafffafffafffafffafffafffaffffffffcccccccc0000000000000000ffccffccccccccccffccffccccccccccfffffffffffffffff000f000f000f00000cc00cc00cc00cc00cc00cc00cc00ccffffffffcccc0000ffffffffcccc0000
  | 6, 5 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff0033003300330033003300330033003300fffffffffffff0f0fffffffffffff0f0aaaaaaaaaa00aa00aaaaaaaaaa00aa00fafaaaaafafaaaaafafaaaaafafaaaaaf0f00000f0f000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x400c02004005
  | 5, 0, 0 => 0x280400c110040060000a038090340050000a050130340050000a048110040050000e0400f0340050380400c020340060100c00c0202c0060000a0240601400501008008010000760100301802014006
  | 6, 0, 0 => 0xa050270440d0018000100c0440509807600022028040301109580005404030050901a6000190100c0440505d80008c0c0440501c1c6000220380403c11035800028210801107c0060000a0380903005001800054040301e0141a60000e040080080d0018000280e0301d01400600015030110141a0718000541b030110141a6000190600c0440505d800058150100c044056
  | 6, 0, 1 => 0xe0dc0c044050018000280e03005070366000220280e0d4110358000d00e01011034006000220280e010110cd8000280e030320702c60000a038040c4000b180008c0c044050a00760000a038300440d0018000382f044050681c60000e06c2f0440506980008c0403005090076000230100c0b80501d8000282d09c050002c60000e0ac2a044050a58000540c044050a01a6
  | 6, 0, 2 => 0x190100c1140505d8000380c0444410c1c60000e0100f0444200180002804104400142960000a010060143f0b180003804044310e40060000a0100c008250018000280e0440d0003e60100c0200202c0001dc000380403c3d0340060000e0200203400071800038040f0110ec006000150100c0141a0e98000b427044050e40060000e0100f0080d0018000e00e01002034006
  | 6, 0, 3 => 0xa0380c0444e0018000880a0380404c0d60000a038110341c1358000280e0d4111080060000a038040444c0018000284b01011004006000040301102c4a01d80002812018110140060000a0d4110144900180002821080111200060000a038350080d0018000280e010020cc0060000e02002034280018000280e0101111c006000150100c044320698000280e01011118006
  | 6, 0, 4 => 0xe030110c81a0718000381b030110c81a60000a0100c044540018000280e0101114c00600022038040200203580008c04030020140760000a08420014240018000280c094240001c60000a08452044050018000380404405144006000040ac41044050a58000280403011014506000150100c0080506980008c040301103407600004030110144f06980005404030110341a6
  | 6, 0, 5 => 0xa0380404431001800028040c4241580060000e010080345a00180e010080080d0000770000a0d406044480018000280e010131080060000403c110345600180016404030110ec0060000e0105804405001800028040442515c0060000a044311580007180008c040301102c076000190100c0444805d800038040080d1540060000a0383309000071800054040301102c1a6
  | 6, 0, 6 => 0xa038630440500180002804044331580060000e010080084200180002806044051880060000a01011184560018000280e180350340060002202821080110158000280e17c110340060280400c0604405001c00028110c4281580060000a038041780d00180003804030110ec5d60000a0380c0445c0018000280e16c11034006000220280c044250718000640c0440505c1c6
  | 6, 0, 7 => 0xa0100c044690018000280e1a0110340060000e19c0403c0d00180002804030250002c600015010110145706980002821080110340060000a0d406014240018000380403c0d0002c60000e0100c044660018000640c044050a0176000220280e044330718000282d09c111940060000a0d40604401001800028350440d158006000190100c0142405d8001900e0100c044056
  | 6, 0, 8 => 0xa084200440b0018000100c044051bc0060000e0100f044010018000280e008330001c60000403011094390018000280e0d40d0002c60000a038040cc000b18000380402002194006000220280404431159800038101b8080140060000a1b4100300b00180008c040440515c0760000a0842000805001800028040446c1580060000e0106b1a8440018000280c008250001c6
  | 6, 0, 9 => 0xa010020c45600180005404030050682c60001903011014171e18000880a0d406044056000150100c04477069800038041ac021100060000a0100c1d805001800038350440d0e40060000e010110cc390018000280e010750340060000a038041d00d001800064041cc110141760000a010130345600180002804044721580060000a038101c40d001800038041c002014006
  | 6, 0, 10 => 0x2804020110040001dc000280c044540001c60000a0d4060440d0018000280e0341c0a42c6000040307d044050698000280e044530001c6000190100c0080505d8000382b044050702960000a010111f07b00180002806044050003e600004020020345600180008c040300501c2c6000190100c0440d05d80008c040307a0140760000a1643c044790018000280e0d411004006
  | 6, 0, 11 => 0xe01085034000b18000380c0443b0708460000e01013034390018000281409c110140060000a0480c0440b001800064040301102c1760000a0442515c0007180a03804008010002970000a08420044830018000280420811014006000810100c0440500180002835018020140060000a038040301120180002827044051fc0060000a0b4270444800180008c7e03011014076
  | 6, 0, 12 => 0x4030110144a01d800064040300505c8a60000a038040c424001800028110cc560001c60000a0100c044250018000b404020020140060000a038040340022580002804044250cc0060000e0100f0440d0018000282d09c050900060000e0100c044880018000380c0443b21c8460000a0100c044860018000280e010130040060000a038110c400071800028350181102c006
  | 6, 0, 13 => 0xa038042481101580402006008050000770000a0380404491001800064040440515c1760000a03804030052418000100c23c110140760000a03804238050018000280c044690001c60000a08420014000b18000280c094000702c60000a038040443300180a0388d020110040070000e010080088c0018000380422c020340060000e01008008010018000280e044310a0006
  | 6, 0, 14 => 0x150100c04405069800028210440525c0060000a0380c04405259800028600d4060140060000a0185f0440500180008420044050e40060000a038040446c0018000285b018110140060000a0383c04487001800038040200d0003a60000c044250e4000718000880a0b4270440560000a03804044950018000280e0cc000702c60000a0d4060449400180024c230100c044056
  | 6, 0, 15 => 0xa01031158000b180008c04280110140760000a27c040300b001800028211481102c0060000a038040309e001800038110cc390001c6000230100c0440501d8000100c044052741a600004030110149c05d800038040200226c0060000e0100f0f49a00180a0100c00c1102c0070009906404030110158000880a0380404431600004030110ec982118000280e0100d0fc2c6
  | 6, 1, 0 => 0x404431158390018000280e010a5034006000190100c014170b18000280c02c070702c60000e02011014a40718000282d09c020140060000a0380404c0d0018000280e28c130340060000a038040447200180003804020a22300060000a038120440d00180003804030a10140060000a0b4270440d00180002804104050a42c60000a038101b80d00180a0100c00801000077
  | 6, 1, 1 => 0x35018110143900180002859010112ac0060000a0103c0449800180002815030050702c60000a038040440d2a98000282d09c1102c0060000e010850440d00180003804020020340060000a0d406014000b180002804044461580060000a03804044052a58000282d09c112a00060000e0100829c0d0018000280e010a60340060000a038040083100180e0100c00c02014007
  | 6, 1, 2 => 0xe0100f03424001800038042cc020340060000e01011034b200180008c04030112c40760000a1640c0448700180002811094330001c60000a2c00c044050018000280e0100c044af60000a0382f0141c0b18000380f0440d0001c60000a01011014ae0018000280e18004034006000190100c044ad05d8000380c014390703660000e0100c044052b18000381003c0c014006
  | 6, 1, 3 => 0xa010a0014070b18000280e0d40d0900060000a010a01e80501d8000280e0100d2e00060000e010b70080d0018000280e010330900060000a038672d80d00180005404030111201a60000a2d40403011015800054040bc110141a60000a038110346200180003804020a20340060000a0100c094240018000380f0440d0a00060280e010030440d001c00038042d011034006
  | 6, 1, 4 => 0xa010110c45600180002804030112e40060000a038112540007180008c0403011120076
  | 7, 0, 0 => 0xe0302a044050e40070000a0380c078050a00070000a0380c044010a00070000a0380c02c280002c70000a03804030480003a70000a30404030110140070000a03804030113000070000a0380c0440d2fc0070000a038042f8050902970000a03804030112f4007000bc05404030110141a70000e0301102c390001c70000e03002014280e40070000a038bb030110340070000a03804030112e80070000a0100c0080b000077
  | 7, 0, 1 => 0xa0380c008cb0140070000e0100f030111200070000a03804044ca15c0070000a038040440532400700022028040301102c5670000a0380c014870900070000a0380c044c80001c70000a038c70440515c1c70000a0100c044051581770000a0380c0448c0a00070000a0440515c560001c7000c6038040300202c0070000a0380c01487314007000c3038c4030110340070000a03804034000a42c7000c3038c203011014007
  | 7, 0, 2 => 0x220280e0100c044d270000a03804044053440070000a34004018020140070000a05404030110340070000a038a309c110340070000a0100c0080d1580070000a038be044050a02970000a038040301133c0070000a038180440515c0070000a03804044053380070000a0100c044cd1580070000a0380401457000cc70280e01006008050002980000a038040304502c00700022038040302b0440570000a038040145a15c007
  | 7, 0, 3 => 0xa03804030053680070000a038040bc110c8007000c3038c4030020140070000a010410440515c0070000a03804030112500070000a010210300b0900070000a0380c014240a00070000a0100c044d9158007000d80380403011014007000990280e0100c0440570000a038d709c050900070000a16404030113580070000a0380c014c50a00070000a03804030d5350007000220280e0100c0342c70000a038040300534c007
  | 7, 0, 4 => 0xa0100c0145a1580070000e0100c38ce20e4007000e103804030111100070000e030e0014280e40070000a03804044050c40070000a37c04030112c40770000a03804030113780070000a31c0c044051581c70000a0380c01424000dd70000e0100c02c240e4007000dc03804020a20140070000a038040301120c007000220280e0100c044db70000a0380403011358847000220280e0102f0440570000a038040444215c007
  | 7, 0, 5 => 0xe35c04020020140070000a0100c104113a80070000a0100c0440513c0070000a0100509057158007000e90280e0100c0140070000a0600c044051580070000a0100c01456000cc70000a164040f0110140070000e0100c044e80e40070000006404030110141760000a03804030022c4007000e70880a038040145770000a03804030053980070000a12c040301102c0070000a0100c044053940070000a0380439011014007
  | 7, 0, 6 => 0xa0100c348560002c70000e0301102c280e40070000a0380c014000703a70000a03810030110340070000a03804030113bc0070000e0100c3b8050e40070000a03804120570002c70000a03804030ed0140070000a0100c3b0110140070000a010710440d1580070000a038040304002c007000eb06404030112b40070000a0540403002014007000220280e0100c0444870000e0100c044ad0e40070000a038040306a120007
  | 7, 0, 7 => 0xe03c0c044050001c70000a038040440d3dc0070000e0100c3d8050e4007000220280e01011014ab70000a0440515c281580070000a03804030f5004007000f40280e010be0440570000a0100c044421580070000e01011034390002970000a0100c044db3cc007000220280e3c80c0440570000e010080440d0001a70000a038041cc111200070000a038043c4110340070000a038113c0570001c70000a038040440515c007
  | 7, 0, 8 => 0xa16404030050002c7000bc038040bc110141a70000a038040080b15c0070000002835018110140060000a0100c044f0094007000e70280e0100c0142c70000a03804030113e80070000a0100c04498120007000e70880a0100c0145670000a03804030113a80070000a3e404030110040070000e0100c0443b0008470000a0380c04405000f870000a03804030113585d70000a0380404c06014007000220280e01020044057
  | 7, 0, 9 => 0xff0280e030050900070000a010710f4051580070000a03804030113f80070000a038043f4110140070000a03835030111200070000a030113c0560001c70000a0100c044051580070000a0106b044051580070000e0100c0ac110340070000a0380403011014fc70000a0100c120560002c70000a03804044fb0340070000a19c210301102c007000220380403011034397000220282d0100c0440570000a340040181102c007
  | 7, 0, 10 => 0xa0380c1a8050001c70000a0380c044320001c7000220280e06c0c0440570000a0381b030110c80070000e010b3030020140070000a03804410110340070000e08c04030112c40070000a010a0044051580070000a0380c0440540c007000bc03804030111201a70000a01011014982ac0070000a0380404401000297000c3038c40301102c0070000a038040440d4080070000a03901030114000070000e0100c044052c8007
  | 7, 0, 11 => 0xa03804430110340070000a038040301142c8470000a038040300505c2c70000e01011120570e40070000a0100c428054240070002203804030020143970000a0380515c000702c70000a054040301102c0070000a0100c0080b1580070000e0100f030050900070000a03804044054200070000a0100c04507158007001060280e03011120007000220280e030110141c70010503804030050e40070000a038040bc11034007
  | 7, 0, 12 => 0xa44404030110140770000a03804030cd0002c70000a03910030110140070010f03804030110140070000a03873044050001c70000e0100c04405438007000220280e0100c0780570000a0380c014280003a70000403011348560e40070000a038040301e0c80070000e010b403011014007000220280e0100c0440170000e0100c044050ec007000220280e0100c02c2c70010d03804020110140070000e0100c0ac02014007
  | 7, 0, 13 => 0xa038040bc020140070000a03804030110151a70000e0100c020a20140070011903804030110140070000a03804044f00cc007000c3038c4031180140070000e03c0c044050a00070000a038040440d0011770000a03804458054540070000a03804030051742c70000a450040440b15c0070000a0380444c110140070000a448210440515c0070280e0100c00c110140080000a0380403002348007000220280e0100c0448c7
  | 7, 0, 14 => 0xa0380403032090007000162f00e0100c0440570000a038040311c46c0070000a038c7030050702c70000403011120560e40070000a0389f0100c0140070000a03005158000702c70000a0380408011034007000dc0100804405158007000220280e0100c014c57000590100c044050e40070000a03804044ab0340070000a038040300236c0070000e01008018020140070000a038040446515c0070000a03011014980001c7
  | 7, 0, 15 => 0xa03804031241200070000a0380402011034007000bc0381b030110141a70000a03818030050002c70000a03804031234880070000a03011014564840070000a03804030021200070000a0388d030110140070000a0380c045200001c70000a0380c0451f120007000220280e0100c014247000220280e030110148770000a0391e010110340070000a038100301102c0070000a038674740515c0070000a37c0403011120077
  | 7, 1, 0 => 0xa0380c1a8050a00070000a038044a4110142970000a0380c044320a00070000a0100c04465158007000220280e35c270440570012803804030110140070000a038041cc050900070000a0380449c0515c0070000a038040312602c007001250380c044440001c70280e010080440d0040080002203804030e00143970000a038040f0110140070000a0b40403011034007000bc0380c044050681c70000a038041c40d0002c7
  | 7, 1, 1 => 0xa4ac04030112600070000a0380515c280002c7000eb06404030110141770000e0100c044050e41770000e0440515c390001c70000a03804080020140070000a03804030054a80070000a40421030110140070000a0100c014983140070000a03804008052ac00700022028040840c0440b70000a03804030420002c7000220280e030110142870000a01006044050003f70000a0100c104050002c7000bc038040301e0141a7
  | 7, 1, 2 => 0xa01011034561ec0070000a03873044050a00070000a0112e018110140070000a0112d044051ec0070000e0100c044cd0e4007000c6038040080515c0070000a0380c0440d0001c70000a038044b0110340070000a19c0c474051580070000a0381b030110340070000a03867010710340070000e0100c0ac1102c0070000a0100c01498090007000220280e03011014dd70000a030110149821c00700022038040301102c397
  | 7, 1, 3 => 0xe4cc04030020140070000a03804031200900070000a038041140515c0070000a03835030050900070000a0380c045320001c70000a038040453115c0070000a0380c4c0050001c70000a3400e010110340070000a038044bc110140070000a03804030052e00070000e0100c0080d0e40070000e010b70300201400700022028040440515c5670000a0b404030020140070000a450040301136c0070000a03804030111dc007
  | 7, 1, 4 => 0xa03804030114e4007001380280e011370440570000a038040449a15c0070000a038040bc1102c0070000a03011014980a0007000bc03804030050901a70000a03804030e01200070000a0380c3c0000702c70000a0380c014070702c70000a038042807a0140070000e0100c044054d80070000a0100c044b10000770000a0380c045350001c70000a038040440d4d00070000a038041ac050002c70000a038040301e034007
  | 7, 1, 5 => 0xa0380c008050001c70000e0100c0145a0e40070000a038042f811034297001060280e030050900070000a0381b030020140070000a37c0c0440501c1c70000e08c04030111200070000a030050a0560002c70000a03804280050002c70000a03804030114ec0070000a038041b8020340070000e31c0c044050e41c70000c04405158390001c70012503804030440900070000a0113a0301102c0070000a038040441f15c007
  | 7, 1, 6 => 0xa0380c0453f0001c70000a0100c114051580070000a038044f811120007000bc0380c044050a01a70000a03804030020040070000e010710440d0e40070000a038040300d3140070000a038044f4110140070000a0380c490050001c7000eb06418030110140070000e01005090570e40070000e0600c044050e40070000e0100c01439000cc70000a03804044054f0007000c60100c008051580070000a0380c045200a0007
  | 7, 1, 7 => 0xa0b404030112a0007000ff0880a0380c0440570000e0100c044420e40070000403041044050e40070000a51c04030113cc0070000a0380404405518007001450280e0100c0454470000a03804030022300070000a038040300250c0070000a038041000515c0070000a5080403011014007001250380c044440a00070000a03804031410140070014003804030020140070000a038040300d0900070000a0380c04487034007
  | 7, 1, 8 => 0xa03804030115288470000a038d709c110340070000a0380404c0c1200070000e0400c020020140070000a038042f802014297000220280e0100c0143a70000a038040801102c0070000e0440515c280e40070000a038040440b2ac0070000a03804030485240070000a34004018112500070000e0100c3800d0e40070000a03804030050014870000a0100c0441f1580070000a0101102c570000770000a0100c0449a158007
  | 7, 1, 9 => 0xa0387e280110140070000a0382d09c110140070000a37c04030050900770000a0392b030790900070000a5440c044051580070000403005090560e40070000a03804031500140070000a0380c0440d0a00070000a038040301153c0070000a03804030112b41770000a03804030403a80070000a0380453811004007000e70880e0100c0143970000a03804030e25340070000a03804030115300070000a038040301152c007
  | 7, 1, 10 => 0xe0100c044050e40070000a0380c380050001c70000a54c0e0100c0140070000e0106b044050e40070280e010080440b0040080000a030410a8110140070000a03804031181200070000a0380c0080521c0070000e0100c120390002c70000a0380c0440d000dd70000a0380403005548007000220380403c0c044057000dc03804020050002c70000a0380c47c050900070000a0b4040301102c0070000a038041c411004007
  | 7, 1, 11 => 0xc044050a0560e40070000a560040301102c0070000e010a0044050e40070000e08c0c044050001c70000a44821030050002c70000a038040313f0900070000a038040301155c0070002202956038040300570000a01011034571580070000a038040d4110340070000a0380c55402014007000eb06404030110140070000a0100c100051580070000e010710f4050e40070000e030113c0390001c70000a0380c044055501c7
  | 7, 1, 12 => 0xa57c21030110140070000a038040440d5780070000a0100c0440b5740070000a03804030650002c70000a03804030115700070000a0380c0440b0001c70000a010210300202c0070000a0380c008050a0007000c3038c40440515c0070000a0381b0301102c0070000a0380456c110140070000a038040300d5680070000a37c0c044050a00770000a03804564110340070000a038d709c020140070000a450040300b0002c7
  | 7, 1, 13 => 0xa01002014571580070000a0100c044db000077000220280e0100c1a8057000220280e0100c044327000bc03804030050683a70000a038040301e02c0070000a038042cc110340070000a0380c0453f0a00070000a03804044b115c0070000a03818030112b40070000e0100c044050980070000a0380c00805000dd7000e70280e0100c1200070000e0100c0080b0e40070000a0380c490050a00070280e010080440b000298
  | 7, 1, 14 => 0xa038040301142d677000c33100c044051580070000a0100c044055980070000a03804030115940070000a03804280115880070000a038042f81102c297000220280e010730440570000a0380c120240001c70000a0380403005590007000220280e58c0c044057000220280e0100515c2c70000a03804030115880070000a58404018110140070000a03804030115800070000a054040440515c007028040300600805000078
  | 7, 1, 15 => 0xa03804030a21200070000a12c0e010110340070000e0100c044055b00070000a038040316b0140070000a038040300d0003a70000a03804030f50340070000a0380c460050001c70000e030050e4000702c70000a03804030115a80070000a038040300b3140070000a03804030115a40070000e08c0403005090007000220280e011680300570000e08c040302e0140070000e0100c02002120007000ff0280e03011034007
  | 7, 2, 0 => 0xa03804030112b4007001120840c044050e40070000a038100440515c0070000e0100c3800b0e40070002202804030051582c70000e0100f030110340070000a0380c044055bc0070000a038040311c3880070000a0380c380050a00070000a038040f4055780070002202804030110149870000a0100c044b11580070000a03804030115b80070000a038040300b0900070000a0380c0440b21c0070000a038045b40c014007
  | 7, 2, 1 => 0xa038040301f0002c7000e70280e030050001c70000a038040309a0002c70000a0397103011014007000bc03804030110c81a70000a0380c0440b0a00070000e0100c044650e4007000ff0280e030020140070000a03804030ee0140070000a038d709c1102c007000220280e0100c045207000220280e0d40c0440570000e08c0c044050a00070000a03804044055c0007000340380403011014007001140100c0440b0e4007
  | 7, 2, 2 => 0xa0101102c571580070000a03804030115e17770000a5d8040301102c007000380380403002014007001060880a0380c0440570000a03804044d20c40070000a03804030f60140070000a5d40e010110340070000e19c0c474050e40070000a0380c0440b000dd70000a5d004030110140070000e0100c044055cc007000224940e0100c0444470000a038040457215c0070000a038040440d00029700125038040306a110007
  | 7, 2, 3 => 0xe0100804405000a470000a03804034570002c70000a03804044d215c0070000a03804030483680070000e0100f0303d0140070000a03804030115e80070000e03008008050001c70000a0380c120240a0007000220280e0100c0440d7001790280e0100c0140070000a038040306a0340070000a0400c044051580070000e0102b0440515c00700022038040440515c3970000e0100f030020140070000a038040300226c007
  | 7, 2, 4 => 0xa60004030110140070000a03804044db15c0070000a0380c474050017f70000a03811334570001c70000a038041cc110340070000a03804030115f80070000a0380c288050001c70000a0380c460050a00070000e030050a0390002c70000a0380c044f30001c70000a038040457d15c0070000e0100c0ac113a80070000a0100c044010000770000a0100c02c0001c2c70000a038042dc110340070017c0100c044055ec007
  | 7, 2, 5 => 0xa03804031850140070000a038a3030116100070000a03804030a22300070000a0100c04498034007000eb06404030450140070000a038040801120c007000220280e0301147c0570000a03804030020c80070000e0100c114050e40070000a038040301160c847000220280e4ac0c0447970000a0380403011015827000040302b044051580070000a03804044d62ac8470000a6040403011014007000220100c04405158397
  | 7, 2, 6 => 0xa03835030110340070000a038040300b0003a70000a03804030f502c007000220280e0100c0453f7000e70280e030050a00070000e0100c0441f0e40070000a03804030110cc0070000a34004018050002c70000a0100c034560002c70000e0100c0449a0e40070000a0100c044d2158007000220280e0100c490057000ff0280e0301102c007001870100c044056180070000a038040444815c007000220280e0100c008057
  | 7, 2, 7 => 0xa63404030110140070000a05404030111dc0070000a03804030116300070000a03804030f30900070000a038040307a2c40070000a3e4040301102c007000bc03804030110341a7000c3038c4030050002c70000a0100c044db1580070000a0100c62c056280070000a03818030110141770000a0102f04405158007000000282d09c110140060000a03804624110140070000a038041cc020140070000a0118803011014007
  | 7, 2, 8 => 0xa03901030111e40070000a0380c044d60708470000a0398f0100c1200070000e0100c100050e40070000a0380c014da0001c70000a0380c044940001c70000a0398e030110140070000a0100c044481580070000a03804030b10002c7001060280e030110340070000a16404030110140070000a0100c008052600070000a03810030021200070000a0380c044052901c70000a038043342415c0070000e0100f0301102c007
  | 7, 2, 9 => 0xa0380464811034007000220280e0100c3800570000a0380c288050a0007000000280e010110c40060000a0380c044f30a00070000a03804030024800070000a03835030020140070000a644040301102c0070000e0100c045900e4007000040301102c390000770000e0106e020110140070000a1b4040301102c0070000a05404030050002c70000e01011034570e40070000a0b4040440515c0070000e03008008050a0007
  | 7, 2, 10 => 0xe0100f044050340070000e0100c0443b1200070000a0381b0440515c0070000a03804030116540070000a0380c0a84001400700022038230100c0440570000a01020044051580070012503804030021100070000a0100c4a4110140770000a030ec044050001c70000a01011014ab1580070000a0380403011650007000220280e030111201c7000bc03804030020141a70000a03811334570a00070000a64c0403011014007
  | 7, 2, 11 => 0xa03804030452b40070000a03804030116680070000a0100c0454a02c0770000e01002014570e4007000220280e0100c0440b70000e0100c0440b1280070000a0380409c0d0900070000a0100c664051580070000a038040306a02c0070000a03804030110141770000a66004030110140070000a038040301165c0070000a03811014570001c70000a03804030a7034007001060280e0300201400700022029960380c044057
  | 7, 2, 12 => 0xa03804030940900070000a03804030020340070000a03804030116780070000a0380c0451f0340070000a67404030110140070000a038040780515c007000ff39c0a0380c0140070000a03804030d63148470000a37c04030110340770000a038040459c15c0070000a03804030113340070000a038040440115c0070000a0380402c570002c70019b03804030110141a7000d001006044050e40070000403011034560e4007
  | 7, 2, 13 => 0x1a303804030116880070000a0380c044050704d70000e0100c044056840070000a0380403011364007001a00280e0100c0140070000a030113c0250001c70000a0100c044050940070000a03804031240340070000e010110143b2ac0070000a038040448c15c0070000a038041cc1102c0070000a03804030d60908470000a0380c044d621c8470000a0380c044ea0001c70000a0100c0440567c0070000a0387e030112c4007
  | 7, 2, 14 => 0xa03804538110340070000403002014560e40070000a0380c014da0a00070000a03804030113280070000a03804014c515c0070000a0380c044940a00070000e69004030110140070000a0100c1f4110140070000a0380c0141c0b08470000a0100c0449802c0070000a0100c0440b3cc0070000e0100c044b10e40070000a03011014560001c7000220280e0100c120247000220280e010130300570000a06c0c04405158007
  | 7, 2, 15 => 0xa0380c0091f0140070000a038040142415c0070000a038110148715c007000220280e0100c4600570000a038040f0111200070000a69c04030110140070002203804030050e42c70000a0380403005000cc70000a0100c044011580070000a03804030056982c70000a0100c02c560002c70000a37c04030020140770000a0392b030021e40070000a0380c008056940070000a0380c044d60a0847000150100c044050e4007
  | 7, 3, 0 => 0xbc038040301102c1a70000a03804030d20002c7000220280e030111202870000e010e0014570e40070000e0100c014390003670000a038046ac110140070000a0100c0448c1580070280e010080440b0340080000a03804030116a80070000a038350301102c0070000a038046a4110140070000a038041c4110340070000a038042f8113a82970000a0100c078051580070000a03804031a80002c70000e0100c0ac050002c7
  | 7, 3, 1 => 0xa03804030db0002c70000a038040bc050002c7001060280e0301102c0070000a010210440b15c0070000a03811014570a00070000a6b80e010110340070000a03804030116b40070000a03804030e00340070000a010be044051582970000e030110143b0001c70000a03804030111080070000a03804030ea0900070000a0100c104110140070000a03804030024fc0070000a03804030116b00070000a038a3030111e4007
  | 7, 3, 2 => 0xa03804044050cc0070000e01008008050002970000e0400c044050e40070000a0100c014241580070000a03011014871580070000a6c804018110140070000e08c04030110340070000a0381101457000dd7000e70880a038040300570000e0101102c570e40070000a038040307a1200070000a038046c4110140070000a03804030116c0007001380880a038040440d70000a0100c014c51580070000a0100c0440b6bc007
  | 7, 3, 3 => 0xa038046e8110140070000e0100c045b9110007001b803804020110140070000a0380403c11034007001b7038040301101400700004030e0014560e40070000a038041ac110140070000a0e00e010110340070000a03804030116d80070000a038040440b6d40070000a03835044050340070000a03804030480002c70000a0380c044ea0a00070000a03804030116d00070000a038113c0330001c7000220280e6cc0c044057
  | 7, 3, 4 => 0xe4ac04030110ec0070000a038080440d0001c70000a0380403011700007000df08c04030110140770000e0100c0143b6fc0070002203804030080080570000a03011014281580070000e0100c0143b3140070000a03804280110140070000a05004030110340070000a0380c008480001c70000a03804045be15c007000220280e030050901c70000a6f4040318b1200070000a35c27044051580070000a039bc030116ec007
  | 7, 3, 5 => 0x220280e0100c2880570000a37c040301102c0770000a0380404c0c0340070000a6f5c20100c01400702804030080440b000078000220280e0100c044f37001c1028040301102c0070000a0388d030110040070000a0301101456000dd70000a0383c044050001c70000a03804080050002c7000040301102c560e40070000e0100c0143b0900070000e030110143b21c0070000e08c04030020140070000a03804014ab0002c7
  | 7, 3, 6 => 0xe030110143b0a00070000a71c0c044056bc0070000a010210301136c0070000a03804031180340070000e0100c034390002c70000a0b404030050002c70000e0100c044d20e4007000ff0880a0380c0444870000a038040312402c0070000a038040440d001c670000a03804044057140070000a03804030117100070000a038040300202c007000220280e010113345770000a0380c0451f02c0070000a0380470c11014007
  | 7, 3, 7 => 0xa03811014577380070000a3400e0440d0001c70000a03804014570003a70000a0380c1e8050001c70000a03804734110140070000a03804730110142970000e0302b0a8110140070000a03804030f00900070000a72c04030110140070000a0100c044057280070000e0100c044db0e40070000e0102f044050e40070000a03804031c9014007000ff0280e0440515c0070000a03804031c81202c70000a0387e03011120007
  | 7, 3, 8 => 0x220280e010270440d7000e70280e0100c0340070000a03804030117480070000a038040f005090007000eb06404030111200070000e0100c044480e40070000a0380c014000702c7000dc03804020110140070000a038040200d0900070280e0100c0080b0002980000e0100c008051540070000a0381b030050002c70000e0100c044057441a70000a03804030450141770000e0100c014397400070000a038040301173c007
  | 7, 3, 9 => 0xa038040308c0002c70000a0380c008480a0007000220280e0100c014da70000a450040301102c007000ff0280c04405158007000220280e0100c044947000220280e030050902870000a03804030e002c0070000a03804044057500070000a038040440d4fc007001d303804020110140070000a6f40c62c050001c70000a03804030010002c70000a03804458110340070000e44404030110141a70000e0100f0440515c007
  | 7, 3, 10 => 0xa3400e0100d090007000223a40a038040300570000e0100c020020340070000a01006044053dc0070000a038042f8050a42c70000a0380c034240001c70000a0383c044050a00070000e08c040301102c0070000a03804030111940070000a0380c0a8111200070000a0100c014560003a70000e01020044050e40070000a038080440d0a00070000e01011014ab0e40070000a03804758110140070000a0380403011754007
  | 7, 3, 11 => 0x1db0380403011014007000220280e01011014577001b803804030117680070000a038041a80515c0070000a038040443215c0070000a0380c014870002c70000a03804030057642c70000a038040440d1ec0070000a03804030a20340070000a03804030117600070000a03804044ea0002970000a0380475c110340070002d0100c044050e40070000403c0c044051580070000a03818030450140070000a038040440525c007
  | 7, 3, 12 => 0xe06c0c044050e40070000a03835030112500070000a0380404c0c02c0070000a0100c0440578000700093028040301102c0070000a3400e0440d0a00070000e0100c020051680070000a0380c1e8050a00070380403008008050000780000a0380477c110140070000a03804030057780070000a03804774110340070000a0100c0440b0680770000a0100c044d62608470000a03804770110340070000a0380c720050702c7
  | 7, 3, 13 => 0x220280e0400c0080570000e0100c044010e40070000a038040311802c0070000e0100c02c390002c70000a038041481102c0070000a03804030023cc0070000a038040300578c0070000a01021030110040070000a010210300b0002c70000a0380c014280002c7000eb0640c044050001c70000a0100c044057880070000a03804030117840070000e03011014390001c7000220280e0100c044ea70000a038d709c050002c7
  | 7, 3, 14 => 0x220280e63c040300570000a03804030114c4007000ff0880a0380c014247001e60280e030110140070002202804030110145670000a0100c0447c1580070000a6f40c62c050a00070000a0100c1a8051580070000a03804030117940070000a03804030117900070000a0100c044321580070000e0100c078050e40070000a039590440d0001c70000a010110149815c0070000a03804008cd15c0070000a0380c014000b0dd7
  | 7, 3, 15 => 0xa0380c034240a00070000a038041c43d2680070000e010be044050e42970000e011ea0440d0e40070000a03804030112680070000a01073044051580070000a0100c104400140070000a038040452015c0070000a038350440515c0070000a0387e030050900070000a03804030117a4007000150100c044050001a70000a03804045e8034007001e703804030020140070000a0100515c560002c70000e0100c0448c0e4007
  | 7, 4, 0 => 0xe0100c014240e40070000e03011014870e40070000a0100c0440d3940070002203804030110143b7000e70280e0100c02c00700125038040444415c0070000e0100c014c50e40070000a038040f011110007000bc038040440515c1a70000e0100c7b8050e40070000a039ed0100c0140070000a0380404c050340070000a038040300d3680070000a038047b0110140070000a039eb030110140070000a038040301107c007
  | 7, 4, 1 => 0xa038040440d15c0070000a0100c045201580070000a0d40c044051580070000a038045640d0900070000a0380c0456a0001c7000230100c04405000077001c1029f00100c0440570000a038be0a8110142970000a47804018110140070000a0380409c020340070000a0380c720050a02c7001b803804030111100070000a05404030110141a70000a03804030117bc007000eb0640403005090007001060280e0440515c007
  | 7, 4, 2 => 0xbc0100c044051581a7000040840c0440b0e4007000ff0280e030050002c70000a03804030117cc0070000e03011014280e40070000e0100c0200202c0070000a03804030116400070000a0380403011015f270000a03804030023588470000a03804044cd7c40070000a0100c0440b0000770000a038040440542c2970000a03804030110940070000a0380c02c240001c70000e35c27044050e40070000a0380403002250007
  | 7, 4, 3 => 0x1060280c04405158007001f806404030110140070000a03804030a202c0070000e0100c044057dc0070000e0100c008057d80070000a0380403011015f57001050280e0100c1200070000e0301101439000dd70000a0380c044ad0001c700004030110143b260007001250100c04444158007000220280e0100c044f070000a038040440d7d00070000a0380c0a805090007000eb0640c044050a00070000a0380c38ce20001c7
  | 7, 4, 4 => 0xa0380c0440510c1c70000a03804030117f00070000a03804030117ec007000220280e0103c0440570000e0100f030050002c70000a03810030020340070000a37c040440515c0770000a0392b0447915c007000220280e010080440d70000a038047e811014007000040440515c560e40070000a038040300b7e4007000190100c04405068077000220280e0100c0084870000a039590440d0a00070000a08c0403011014077
  | 7, 4, 5 => 0xa448210301107c0070000a038040453f15c0070000e01008008050340070000a03804030118040070000a03804030118000070000a0380409c111080070000a038044900515c0070000a0398f0100c0340070000a7fc04030110140070000a03804030117f80070000a34004018110140070000a0100c0440d1580070000a03804044057f40070000a038040080515c0070000a03811034000702970000a0381147c0515c007
  | 7, 4, 6 => 0xe0100c0443b0340070000a4ac0c0447915800700022028d0038040440d70000a03804030112c40070000a80c0403011014007000220280e0100c1e80570000a03804030ad0900070000e0102f044050001a7000220280e030110341c70000a16404030111200070000e19c0403c0c0140070000a03804031233880070000a03804030023a80070000a0380c00805000f870000a0840c080110140070000e0100c0ae02014007
  | 7, 4, 7 => 0xa038040300b3680070000a0100c490051580070000a03804280112c40070000a038040440d1540070000a0380c02c240a0007000220280e0100c0142c70000a03804030118180070000a03804030320002c70000a708040301102c0070000a03804030118140070000e0100c0440d4380070000a05404030110140070000a038a309c110140070000a0100c008051580070000a0301147c051580070000a0380481011014007
  | 7, 4, 8 => 0xa03804030111201770000a03811120570001c7000220280e030020141c70000a038041cc050002c700022029bd0100c62c0570000a0380c044ad0a00070000a038043800515c0070000e010080440581c0070000a0380403005000367000220280e0100c0453b70000e0100c014390003a7001050280e030050001c70000a0100c0453f1580070000a03804034240002970000a0380c38ce20a0007000ff0380c044050e4007
  | 7, 4, 9 => 0xa038040440b15c0070000a0388d03011034007000220280e0100c0342470000a03811034280002970000a0100c044052740070000a0395f09c110140070000a0100c0440b0020d70000a0100c830110140070000e0100c008050ec0070000a0380c044330001c70000a038040440d0020b70000e08c040440515c0070000a03011348560001c70000a03804044058280070000a03804824110140070000a8200403011014007
  | 7, 4, 10 => 0xa84c04030110140070000a1640c044050001c70000a0380484811034007000220280e1f80c0440570000a03804031200002c70000a0100c380051580070000a03835030050002c70000a8440e010110340070000a0103501811014007000220280e0100c8400570020f03804030111100070000a038040f011034007000040302b104110140070000a3400e0d4110340070000a03804838110140070000a0100c014980002c7
  | 7, 4, 11 => 0x280e010080440d0000780000a0380404c0515c0070012503804030440002c70000a6f4040318b480007000230100c044051580070000a0380403048168007000bc03804030050682c70000a03804030110161670000a03804030023c00070000a03804030115c8007000220280e0100c5400570000a038040440d002157000220280e030110342870000a03804030118500070000a038c7030111201c70000a03011120560001c7
  | 7, 4, 12 => 0xa0392b0f0111e4007000223ac190100c0440570000a03804020020340070000a0100c34824158007000220380403011014397001060280e030050002c70000e0100c1a8050e40070000a0100c0440b1580070000a03804030118600070002202953038040300570000e0100c044320e40070000a03804030110161770000a038041202415c0070000a03818030111200070000a038100300202c0070000a0380403048000cc7
  | 7, 4, 13 => 0xa0380403011348007000220280e011590440d70000a0100c10411120007001050280e030050a00070000a0100c0461d1580070000a03804044058700070000a038044600515c0070000e0100515c390002c70000a038040f0020140070000a038046ac111200070000a038040307a0340070000e0100c0461b8680070000a03804030116a00070000a03804030058640070000a0398f0100c02c0070000e0100c0ac11014007
  | 7, 4, 14 => 0xa03804030118800070000a03804030115f40070000a038040300587c2c7000220280e0301102c1c70000a03811120570a0007000220280e030020142870000e05404030110141a70000a03804044ab000847000000380403c110340060000e0301101439878007000eb064041cc110140070000a0380c0440505c1c70000a038040300d0002c70000e01073044050e4007000f40280e010110340070000e0100c04444000437
  | 7, 4, 15 => 0xa0100c120241580070000a03804030118900070000e0100c0443b02c0070000a038040301188c0070000a16404030050900070000a6f4040318b0340070000a01013030051580070000a038040301136c007000220280e0302a0440570000a038040bc11014007000e70880a038040304870000a0380c044cd0001c70000a03804030118880070000a03011348281580070000a0380c474058840070000a038101c40c014007
  | 7, 5, 0 => 0xa0100c460051580070000403005158390002c70000a038041ac111200070000a3400e010020340070000a03011014250001c7000e70280e0100515c0070000a0380c898020140070000a0100c044311580070000a038041d40c0140070000a12c04018110140070000a038041d00c0140070000a038041cc115700070000a37c040307a0140770000403011014980e40070000e0100c044058940070000a0380c0080d0001c7
  | 7, 5, 1 => 0xa03804280111200070000a1640c044050a00070000a03804020111080070000e08c04030110140770000a34004044051240070000e0100c045200e40070000e0d40c044050e40070022903804030110140070000a0380c47c050002c70000a038040322802c0070000a37c040300501c2c70000a0392b030790002c70000a038041c43d1200070000a038040462715c0070000a0380403011120007000000280403011094006
  | 7, 5, 2 => 0x220280e0100c02c2470000a03804044052ac0070000a038710440d0001c70000a03804031c80342c70000a0387e030110340070000a03804044058b40070000a84404044058b00070000a03804030050901770000a03805090570001c70000a038040313f0002c70000a0380c01400070cc70000a0100c0462b1580070000a0380c0145a0001c70000a0100c0462a02c007000ff0880a0380c0440d70000a0301112028158007
  | 7, 5, 3 => 0xe8cc04030020140070000a03804044f315c0070000a7e004030110140770000e8c80403011014007000e702804030051580070000a03804032310140070000a03804030cd0900070000a8c0040301102c007000220280e0100c38ce270000a038041c5040140070000e0122f044050e40070000a03804030118b80070000a0380408011014007001060380c044050e40070000a0388d0301102c0070000e010080080515c007
  | 7, 5, 4 => 0x220280e0301102c2870000a3400e010111080070280e01008044050040080000a0380c044050a0177000ff0880a0380c0080570000a8d4040301102c007000eb06404030110340070000e0100c0440d0e40070000a0b404030110140070000a038048d0110340070000a0380c044420001c70000a03041044050001c7000220280e0100c044ad70000a038040f01102c0070000a038042880515c0070000a0380c045ac0001c7
  | 7, 5, 5 => 0xa0380c0080d0a00070000a0100c046381580070000e08c040307a0140070000a03811014330001c70000a038048dc0d0002c70000a038c7030050901c70000a03005090560001c70000a0387e030020140070000a0380c7211f0142c70000a0380c044cd0a00070000a8d80403011014007000220280e01011034297000e70880a0380c0141c70000a038041cc112b40070000a37c7e030110140770000a404210301102c007
  | 7, 5, 6 => 0xa038041c40d0900070000a010be104110142970000e08c04030050002c70000a038710f4050001c70000a0100c044f31580070000a0380c0a8110340070000a038040307a02c0070000a03818030050900070000a0386b044050001c7000000280e0d4110340060000a038040440d0004d70000a038041b8110340070000a0380c120000702c7000dc0380402011120007000000280e010110cc006000040300800805158007
  | 7, 5, 7 => 0xa03804030116700070000a03804030110040070000a038040300b0002c7001790880a03804030057000220280e8f8040300570000a038040463d15c007000eb06404030020140070000e0100c008050e40070000a01011334571580070000e0301147c050e40070000a0840c044058f00070000e0100c044058ee3a7000df0100c044050e40770000a0100c044058e40070000e4ac0c044790e40070000a0100c28805158007
  | 7, 5, 8 => 0xa03805090570a00070000a6f4040318b02c0070000a0100c0464002c0070000a03804030118fc0070000a0380c01428000cc70000a16404030111100070000a03804564020340070000e0100c0453f0e40070000a03804030112300070000a038040301150c0070000a0380c0145a0a00070000a03804030420900070000a0100c104050900070000e0100c490050e40070000a44821030111200070000a038a0044050001c7
  | 7, 5, 9 => 0xa03804031ee014007001050880a038040300570000a44821080110140070000a03804030119080070000a038670311d1200070000a9040e0100c0140070000a0380c0a8020140070000a038042f8110142970000a038047a8110340070000a0d40c018110140070000a0380c0141c0a42c70000a03804044d615c8470000a038710440d0a00070000a0380c0080b0001c70000a03804014da15c0070000a038040449415c007
  | 7, 5, 10 => 0xa03804280050900070000a0380c04555014007000e70880a0380c0142870000e08c7e03011014007000220280403011348567000ff0880a0380c0440b70000a0380c3c0240001c70000a010270440d1580070000a038041ac05090007000220280e010111205770000e0100c044449180070000a0380c044420a00070000a03041044050a00070000e0100c914110140070000a03804032440140070000a0100c04643158007
  | 7, 5, 11 => 0xe0100c380020140070000a0386b044050a00070000a03804032480140070000a0100c044d291c0070000a0380c120280002c70000e03011120390001c70000a0b404030111940070000a0100c044d6158847000dc03808044050001c70000a0100c014da1580070000a03804031c802c2c70000a0100c044941580070000e0100c380050e40070000a0387e0301102c0070000a03804020111940070000a0300509028158007
  | 7, 5, 12 => 0xe0100c0ac400140070000a03a4a030110140070000a038a0044050a00070000a0100c01456924007000dc03804020112300070000a4500c0440b0001c7000eb064040301102c0070000a0380c04405000dd70000e0100c0440b0e400700022028040301112056700022028590100c044057000c603804030021200070000a03804044ea15c0070000a038710f4050a00070000a03804564111080070000a0101101431158007
  | 7, 5, 13 => 0xe0100c044320001a70000a0380c0080b0a00070000a038040bc117bc0070000a0398f0100515c0070000e0100c044d60ec847000ff0280e9300c0440570000a03804030113200070000e0100c92c050e40070000a01011014571580070000a0380c044650001c70000a038042d8110340070000005404030110141a60000a039d6044050001c70000a03804030022b40070000a038100080515c0070000a0380403045120007
  | 7, 5, 14 => 0xe0107103c110340070000a038041c0110140070000e0100c214050002c70000a038044b81103400700125038040301193c007000220280e0440515c1c70000e0100c120240e4007000dc03804020050900070000a0100c044ea1580070000e01013030050e40070000a03804030116f80070000a0380c0a81102c0070000a9380e010110340070000a038040080d0002970000a038040440d0003f70024d0380403011014007
  | 7, 5, 15 => 0xa038041cc110141770000a44821030050900070000a038040301194c0070000a0380403040120007000ff39c220280e0300570000a0380c044059481c70000a03804030f30002c70000e01251030110140070000e9400403011014007000220280e0100c044cd70000e0100c460050e40070000e010110143b15c007001050280e0100c0340070000008c04030110140760000a0400c008051580070000a038040801107c007
  | 7, 6, 0 => 0xa03804044059640070000a1b40e0400c014007000c60380c008050001c7000ff0280e030110140070000a03827044059600070000a03804030650900070000e03011120280e40070000a038040301195c0070000a0380495811014007000dc03808044050a00070000e01255020110140070000a03a54030110140070000a63c04030051580070000a450040300b0900070000a03804334570002c7000220280e0100c0080d7
  | 7, 6, 1 => 0xa038040301196c007000220280e0100c014cc70000e0125a0301101400700004030110143b1580070000a038d709c11194007000e703804030050e4007000220280e0100c0145a70000a03804044420002970000a4500c0440b0a00070000a0380c114050001c70000a01041044050002970000a03804044f015c0070000a03804030f50140070000a038041ac11110007000220280c044051581c70000a0380c045e50001c7
  | 7, 6, 2 => 0xa0100c008d21580070000e0107103c3d0140070000e0100f030110140070000a0380c0441f0001c70000a34004018111200070000a038040301126c0070000e0100c380059740070000a0380c0449a0001c7000220280e010710440d70000a16404030110340070000a0380c044650a00070000a038040084815c0070000a0380c0440505c787000220280e010050905770000e9700403011014007000220280e0600c044057
  | 7, 6, 3 => 0xa03804030d60b0847001400380404405980007000220280e0440515c2870000a03804030940002c70020f038040301197c0070000a054040bc110140070000e03005090390001c7000220280e0100c0444270000a0380403005000897000c3038c4030111200070002202804030410440570000a5580e0100c0140070000a038181cc110140070000a0380409c0d0002c7000000280e010130340060000e0100c0465e0e4007
  | 7, 6, 4 => 0xa0301102c0001c1c70000a0380c044250001c70000a03804030119840070000a05404030111200070000a03804030110341770000e01011334570e40070000a0100c008481580070000a03811034570001c70000a16404030020140070002202804030050905670000e0100c288050e40070000a0380c100050001c70000e0100c044f30e40070000a0100c044980008470000a4ac59030111e40070000a0100c044f0158007
  | 7, 6, 5 => 0x220280e0100c0440570000e0100c044051280070000a03804990110140070000a03804030111f00070000a03804030110c80070000a0103c04405158007000220280e0106b0440570000e0106e02002014007000190100c044050001770000a038041ac6a0140070000a03a63030110140070000a1b4040300202c0070000a03804030119880070000a038041e80515c007000220280e0100c1202c70000a010080440d158007
  | 7, 6, 6 => 0xa038049a011014007000220280c044050a0567000220280e010a00440570000a03963030110140070000a0380499c114fc0070000a03804030050026670000a03804014570002c7000c60380c008050a00070000a03821080110140070000a038040301f0900070000a038040309a0900070000a0100c044055280770000a03a6504405408007000ff0280e030110141c7000220280e010710f4057000220280e030113c01c7
  | 7, 6, 7 => 0xa038c7030110341c70000a34006044050001c70000a03011034560001c70000a03804030ea0002c70000a06404030110141770000a03804030020141770000a03802014570001c70000a038045a00c014007001c10880a0100c0440b7001050280e0100c02c0070000e0100c22c020140070000a6f40462c0515c0070000a038042f8400142970000a0380c114050a00070000a038041cc11014007002690380403011014007
  | 7, 6, 8 => 0xa0380c044059b40070000a0100c044052600070000a340040440d1580070000a03804030023340070000a5840e010110340070000a038040326c0140070000e010270440d0e40070000a038040300d1680070000a03810030111200070000a0100c1e8051580070280e0100c0080d0000780000a038049ac110140070000a0380c0441f0a00070000e0100c044059a81a70000a0380c0449a0a0007000220280e0100c0080b7
  | 7, 6, 9 => 0xa03804034247d0007000ff0880a038110145770000e0100c014da0e40070000a03804030110166e70000e0100c044940e40070000e03005090280e40070000a038046241102c0070000a0100c014560002c700093028df0100c0440570000a0100c02c2400007700000038040200203400600140038040080515c0070000a038040342415c0070000a03818030110340070000a34004018110040070000a038040300d000cc7
  | 7, 6, 10 => 0x125038041ac111100070000a038c7030020141c70000a0540c044050001c70000a03002014560001c70000a0380c100050a0007000bc03804030110141a70000a038047200515c2c70000a038040f0113580070000a0387e0440515c0070000a0541b030110140070000a0100c104110340070000a0380c044489c00070000a0380c044b10001c70000a03804030110166f70000a03804030114800070000e0100c044d60e4847
  | 7, 6, 11 => 0xa0380409c110040070000a0381803002014007000e70880a038040300d70000a038049d0110340070000a03804030119cc0070000e0100c0ac111200070000a038c7031240141c70000a0301102c28000077000220380403011120397000220280e030050702c7000223700e010080440570000a0380c044059c80070012503804030111100070000a03804030059c40070000a164040301102c0070000a03811034570a0007
  | 7, 6, 12 => 0xa03804030110340070000a0380c044059dc0070000a038041ac1103400700022029140100c0440b7000ff0880a0301101456700022029120840c0440570000a03804044059d82970000e0100c23c11014007000eb064040440515c0070000e01011014570e40070000e0100c0143b0002c70000a038041c4020340070000a34004018050900070000a054040301e0140070000a0100c034241580070000a03804030119d4007
  | 7, 6, 13 => 0xa03804030119e80070000a03802014570a00070000a03804030059e40070000e0100c044ea0e40070000a0100c720051582c70000a1f80c04405158007000220280e0100c0446570000a038040bc111200070000a03804030021080070000a03804044056d40070000a0100c104020140070000a03804030119e0007001b803804020110340070000a038041c43d0340070000a03804030119a8847000c3038c403005090007
  | 7, 6, 14 => 0xa03804030119f40070000e0400c008050e40070000a0540403005090007000220280e19c0c4740570000a03804030f00002c70000a03804030119f00070000a0382a0440515c0070000a038049ec110140070000a03804030114d40070000a03804030b10900070000a34006044050a00070000a03011034281580070000a03804280110340070000a038040301102c1770000a0381102c570001c70000a03804030114c8007
  | 7, 6, 15 => 0xe0100c00805a080070000a0380c008f00001c7000e70280e0100ca040570000a038040200d0002c70000e011ea044057d80070000a038041ac020140070000a37c04030110140770000e63c04030050e40070019b06404030110140070019b03804030020140070000a0380c044056940070000403011014560e4007000dc0380404405154007002800280e0100c044d670000a038049fc110340070000a038049f811014007
  | 7, 7, 0 => 0xa0380408011120007000220380c044050e41c70000a0301102c560001c70000a03804044ab1200070000a0540c044050a00070000a03002014281580070000a03804280020140070000a37c04280110140770000a011590440d1580070000a0380c044b10a00070000a038041c4111080070000a038040f0050002c70000a0380404c110340070000a0380c0a8113a80070000e0100f030112680070000e0100c020050003a7
  | 7, 7, 1 => 0xaa14040301102c0070000a03804044cd0340070000a03804030050fc2c70000a0380403011a100070000a0380402c2415c007000223180e0100c0080570000a038180301102c0070000a038040300b000cc70000a0302a044051580070000a038040300b1680070000a0380404431158007000220280e030050a02c70000a0380403011a0c0070000e0302b044050001c70000a03804030114fc0070000a038c70301102c1c7
  | 7, 7, 2 => 0xa0100c04405a240070000a0381b0bc110140070000a3400e0100d0002c70000a03804044ad15c0070000a0100c04405a200770000a0380403011a1c007000220280e0100c1140570000a0100c044051fc0070000a0b40403011120007000227980a0380c0440570000a0380438ce215c0070000a0380c034000702c7000dc03804020110340070000e0100f018110140070000e3100c04405a180070000a0380c044d20001c7
  | 7, 7, 3 => 0xe0100c044f00e40070000a03804030e00140070000a038048dc110340070000a03804030112a00070000a0380404405a2c0070000a038041cc450140070000a0381102c570a00070000e010be0ac110142970000a4482103011034007000220280e0100c0441f7000220280e0100c0449a70000a0100c1041102c0070000a0380c044db0001c70000a0382f044050001c7000eb0100c044052700070000a0128a0301102c007
  | 7, 7, 4 => 0xa0b404020110140070000a0380c04405a380070000a0100c38ce21580070000e08c04030110140070000e0100c0ac050900070000a03804a34110340070000e0100c008480e4007000dc03804020020140070002203804030050903970000a0100c02c241580070000a0100c0440b0028c70000a0380c044480001c7000e70880a038040300b7000000280c044250001c60000a0381b030111200070000a038040bc1e014007
  | 7, 7, 5 => 0x220280e0100c1000570000a038101b80c0140070000a03804030d20900070000a038041c43d02c0070000a01291030110140070000a038040301102c0070000a0100c044ad1580070000e0103c044050e40070000a038040301e1200070000a0380403011a400070000a038041ac1102c0070000a0100c04405a3c0070000a038670311d0340070000002821080110140060000a6580e030110140070000e010080440d0e4007
  | 7, 7, 6 => 0xa0387e0307a0140070000a0301102c281580070000a038042801102c0070000a03804030118740070000a03820044050001c700022028040301102c0770000a450040300202c0070000a03811014ab0001c70000a44821030020140070000a03804030110169270000a0b40c09c11014007000220280e010110345770000e06404030110141770000e01008044020340070000a038040300505c8a70000e08c0428011014007
  | 7, 7, 7 => 0xa03804030c51200070000a01011348311580070000a0387e030050002c70000a03804030050029470000a03804a4c110140070000a05004030110140070000a01011034560002970000a03804030021940070000a038042f8111202970000a03804030db0900070000e0100c0152a0e40070000a038040bc050900070000e0302b044050a00070000a038040324b014007000ff0880a0380c0142c7000220380c044050a0397
  | 7, 7, 8 => 0xa03804030110c40070000a0380422c11034007000bc0280e030050702c7000c60380403002034007000d0038040440d0e40070000a0380403011a58007001050280e0100515c0070000a03804020110040070000a03804030480900070000a0380c044871200070000e0100c1e8050e40070000a0380c04479a540070000a0380c034280002c70000a0380c044d20a00070000e03011034390001c70000a0b40c044050001c7
  | 7, 7, 9 => 0xa01011348571580070000a0129a044051580070000a03804a6411034007000000280e044330001c60000a0380c04405072987000eb06404030050002c70000e0100c380480e40070000e0100c014390002c70000a038041481101400700022028d0010060440570000a03804020112300070000a03804a5c110140070002202804030110345670000a0380c044db0a00070000a0382f044050a0007000220280e01002014577
  | 7, 7, 10 => 0xa03804044424fc0070002230c0e3100c0440570000a0380403011a800070000a03804014ab0900070000a03811014872ac0070000a0380401457a7c0070000a0392b010112ac0070000a038040301152a9e70000a038d709c111200070000a03804031570002c70029d0280e0100c0440570000a03804014ab3140070000a03804a70110340070000a03835018110140070000a038040329b1200070000a0380403045034007
  | 7, 7, 11 => 0xa0380c078050001c70000a0100c10411a840070000a0380c04448000dd70000a0381b0301e0140070000a03804030118ac0070000a038040440d9800070000a0380c044010001c70000a0380c02c000702c7000dc038040201102c0070000a6f40e0400c0140070000e0100c730110141a70000e03002014390001c70000a03804080050900070000a038045640d0002c70000a0380c044480a0007001bd0100c62c050e4007
  | 7, 7, 12 => 0x220280e0100c046067000e70280e0100c0140070000a038046ac113cc0070000a010111205715800700022028150100c044057000220280403002014567001380280e010110340070000a164040440515c0070000a05404030110c80070000e0100c034240e40070000a0b404030050900070000a0380c0448c0001c70000a3400e010110040070000a0380c0a8050002c7000220280e0100c044b17001050280403005158007
  | 7, 7, 13 => 0xa03804030022680070000a34035018110140070000a03804a98110140070000a03804030119780070000a03804030400340070000a038be044050702970000a0380404405a96157000ff0880e030110143970000a039b3030110140070000a0380403005a900070000a0100c044d202c0070000a03820044050a00070000a03804030a60140070000a448210301102c0070000ea8c0c04405a880070000a03811014ab0a0007
  | 7, 7, 14 => 0xa0380403011ab00070000a03804aac110140070000a03804aa8110140070000a0380403011aa40070000a0380403011aa00070000a0381b030050900070000e03011034280e40070000a0b40c044050a00070000a0380403011a840070000a0380403011a9c0070000a0380c014c50001c70000e0100c720050e42c70000a038040450b0342970000a35c2d09c110140070000e1f80c044050e40070000a038040300207c007
  | 7, 7, 15 => 0xa03804030010900070000a038040440515c1770000a0380403011ad40070000a6c80e010110340070000e0100c214110140070000a0380c0440bad0007002b3ac80e0100c0440570000a0380403011ac40070000e0100c020020140070000e0100cac0050e40070000a03804030118e0007000190100c04405abc0070000a038670311d02c0070000a0380c014240001c70000a03804032ae0340070000a03804ab411014007
  | 7, 8, 0 => 0x280404431158006000ff0280e030111200070000a0380403011ae00070000a038040080d15c0070000a03804030ad0002c70000a0380c04405adc0070000a038040308c0900070000a03804044cd15c007000220280e0400c0440570000a0380403011014aa70000a03804030113cc0070280402006044050000780000a010a0044050000770000a0100c04405ada0d70000e030e0014390001c7000220280e0101102c577
  | 7, 8, 1 => 0xa34004018110340070000e0102b044050002970000e011590440d0e4007
  | 8, 0, 0 => 0xa03804030111100b0020000280e0100c044050004380000a03a350100c044050020000280e0100c04405628008000c60280e0100c044480020000280e01071030020140080000a03804030e0044050020000280403011348051580080000a038049d00c044050020000280e0100c044058ec0080000e0100c0451d014390020000280e0100c04405ae40080000a03804044051205700200002a3003804030110140080000a038190100c044480020000280e03011014570a0008
  | 8, 0, 1 => 0x280e0100c014da001c000000a0380403011250007000000280e0300509028001c000880a03804030110340080000a0100c04405120560020000280e03011014e20a00080000a0380c38c11014000720000280e0100c28011014008000000280e010270440d001c000280e0100c04405ae80080000a038670100c014000b20000280e011590440515c0080000a038041c40c0f4050020003ac0a038040301102c0080000a038040306b0440500200030c0e0100c044050e4008
  | 8, 0, 2 => 0xa03804032c2044050020000380403011014280e40080000a0380404c0c044050020000280e0100cb04110140080000a03804030110351b002000028042f80c104110140080000a03804032c0044050020000280e0100c04405afc0080000a0380403008014000b20000280e012be030110140080000a4500e0100c0444800200002abd03804030050002c80000a03804032bc014000b20000280e0100c9fc11014008000000280e0100c044d6211c000280e0100caec11014008
  | 8, 0, 3 => 0x220280e0100c008050020000880a03804030110140b80000a038045380c0440b0020000280eb0c0403011014008000000280e0101101457001c00028df03804280110140080000e0100c044050e4000b20000280e0640c044050001c80000a0100c04405159860020004940e0100c044050e40080000a6f40e0100c62c050020000280e0100c046400140080000a011590301101456002000028df0380403011014008000000880a0380403011121c000280e0100c04448090008
  | 8, 0, 4 => 0xa038040301101688002000038670100c044050e4008002c50280e0100c044050020000280e0100c044d61200080000a3400e0100c014000b20000000a03804030113a80070000a0100c0440515a470020000280e010be030110140080000a03804030020140d0020003700e0100c020110140080000a03804030e3014240020000280e010710301102c0080000a0380403011b10050020003180a0380c044050001c80000a0380403011334050020000280e0100c48c11014008
  | 8, 0, 5 => 0xa03804a340c044050020000280e0100c04405000848000220280e0100c0458b0160000280e01011358052ac0080000a0392b01011014570020000280e0640403005090008000000280e63c0403005001c000280e31c040301112000800000028040301101456001c000280e01011014570002980000ab180e0100c044050020000280e35c04030110140080000a0380c38c11014280020000280e0123703011014008000e70280e0100c044050020000000a0381003002014007
  | 8, 0, 6 => 0xa0380403011014420020000280e0100cb1c11014008000220280e0100c0440515e0000380403008044020140080000a0380403011014005fe000000220280e030110141c70000a0380c04405090000720003180a03804030050900080000a0380403011016070020000380403008044050e40080000a038041c4110140d002000029140380c044050001c8000222f00a03804030110160003ac0e06404030110140080000a0380403011015830020002f00a03804030110c8008
  | 8, 0, 7 => 0xa0380c044d6014000720000280e0100c044050005d8000d00380403011014390020000280e0100c014480002c80000a038040301102c0d0020000280e0100c044050001a80000a0112d03011014560020000280e0100c044059180080000a0380403011016b60020003180a0380c044050a00080000a4ac0403011014560020000880a038040301102c0080000a0100c04405158000a60000280e0100c044050001780000003804030110143b001c000280e0640c044050a0008
  | 8, 0, 8 => 0xa038c703011014000720000000a03804030021200070000a038040301101658002000000220280e0100c0142470000a0380403011120005de0000280e0129c03011014008000220280e0100c0440538a0000280e01299030110140080000a03804030111200001e0000000a03804030113c00070000a4500e0100c014240020000280e99404030110140080000a0380c044f0014000720000280e0100c22c110140080000a6f40e0100c044480020000280e0400403011014008
  | 8, 0, 9 => 0xa038040301162c0d0020000280e0100c04405368008001380280e0100c04405002000000220280e030110142870000a0380c04405090280020000280e0100cb20110140080000a038d70100c044650020000280e0100c0461b0140080000a4500e03011014280020000280e0100c0080502c0080000a3e40e0100c0440d0020000280e0100c04405980008000000280e0103c04405001c000280e01159030050002c8000000280e010080440d001c005000a038040440515c008
  | 8, 0, 10 => 0xa0380403011016cb0020003ac0a038040440515c00800000028d0038040440d001c0039c220280e0100c0140080000a0380404405110570020000000a038040307a0140070000a0380403011034570020000000a0380c0440d0001c70000a03804032ca044050020000280e0100c018110140080000a03804030d6014240020000280e030113580521c0080000a0392b0100c044d60020002f00a03804030110340080000a03804030d6014c5002000b240a0380403011014008
  | 8, 0, 11 => 0x280e0300201400071c00029140100c0440502c00800000029bd0100c62c05001c000286d0380403002014008000220280e0100c38c110160000280e030110140001c1c8000bc0280e0100c00805002000029b203804030110140080000a0380c044d6014280020000280e0100c046cc0140080002202ab20380403011016000029bd0380c044050001c8000000280e0100c014000b1c000280e4ac040f0110140080000e0100c04405120390020000280e31c0403005090008
  | 8, 0, 12 => 0xe0100c044050e61a0020000280e0100cb44110140080019b0280e0100c044050020003ac0a0100c044051580080000a0380403011034e200200002ad003804030110140080000a0100c04405110560020000280e0100cb3c110140080000a71c0403011014560020000280e0100c044051940080000a340040300604405002000038045640c044050e40080000a038c703011014280020000280e0100cb38110140080000a03804b340c044050020000280e0100c0080515c008
  | 8, 0, 13 => 0xa0380499c0c044480020000280e010be03040014008000000280e1f80c04405001c00029bd03804030050900080000a0380403011348560020000280e4ac04030050002c8000220280e06404030110160000280e63c0403011014008000003fc220280e03011015c0002ad303804030110140080000a0380403005000290b2000704220280e0100c0440580000a03804030110168200200002ad203804030110140080000a4480e0100c044050020000000a038040300d090007
  | 8, 0, 14 => 0xa038590100c044050020000280e0100c044057c40080000a03804032d504405002000029bd0380c044050a0008000003ac190100c04405001c00b500a038040301101400800000038040301101439001c000280e0100c72011014008000dc0280e0100c04448002000088c60280e0100c0440580000a03804030050900001e0000000a0380c0440d0a00070000a038041c411014570020000280e0100c04448350008002b30280e0100c044050020000000a03804031c80142c7
  | 8, 0, 15 => 0xa0380403011120390020000000a0380c0a8110140070000a03804030e30440d0020003700a03804020110140080000a038040301102c57002000028041c40c04405158008001450880a0380403011016000028df03804030112c4008000000280e0301102c00071c000000a0380c008050a0007000220280e7c004030110160000000a0380456411034007000bc0280e0100c0440b0020000280e03011014280000780000a0380403011120560020000280e0100c0458b02c008
  | 8, 1, 0 => 0xe4ac0403011014390020000280e0100c04405b580080000a03804030110167600200030c0a03804030110140080000a0380403011008480020000280e0100c0440b97c0080000a03804030110140059e000038040301101439000298000220280e0100c044050920000380403008044050001a8000220280e0100c4dc110160000280e010f1030110140080000a03804030110141f0020000280e0100c04405268008000220291403804030110160000280e0100c47011034008
  | 8, 1, 1 => 0x280e0100c02c24001c0002ad903804030110140080000a0100c0440502c0001e0000280e0100c0440b3880080000a03ad80100c044050020000280e0100c044050025280000a0380404405034570020000280e0100c044fb0140080000a03804030e3008050020000280e0640403011034008000dc0280e03011014000720000380403011014395ec0080000a03ad70100c044050020000280e0100c0443d120008000220280e01011014570020000280e0100c044053dc008
  | 8, 1, 2 => 0x220280e31c04030110160000280e0100c0bc110140080000a0380403011014003760000880a0100c04405158008001250280e0100c044050020003ac0a03804030050002c8000000280e0100c044ad001c004940a038041ac110140080000a0380403005110000b20000280e0100c410110140080000a0380c04405158000720003700a0380403011230008000000280e0100c38ce2001c003180a0380403011034008000220280e0100c044d60160000280e0100c04405124008
  | 8, 1, 3 => 0xa03804a280c044050020000280e0100c044057440080000a0100c044d6014980020000280e0100c04405b740080000a0380445811014570020000280e0100c044055e0008002dc0280e0100c0440500200002804030110140d1580080000a0380403005092db0020000000a038040440d0002970000a0380c044050e4000720000280eb680403011014008000000280e0301102c28001c000280ea1404030110140080000a038190100c008050020000280e0100c04405510008
  | 8, 1, 4 => 0xa0380403011014b10020000280e0100c014241580080000a038040301101400a32000000220280e0100c0440d70000a0380403011034240020000280e030110f4050001c80000a038670100c044050020000280e44404030110140080000a4500e0100c0440d0020000280e010c4030111200080000a03804032df04405002000b780a03804030110140080000a0380403041044050020000280e03011008050001c8000c60280e0100c008050020003700a0380403005090008
  | 8, 1, 5 => 0xa0380403011016af0020000880a6f40e0100c0440580000a038040440515d1500200002abd03804030110140080000a03ae20100c014000b2000b840a03804030110140080000a0380403011af0050020000280e47804030110140080000a03804b800c044050020000280e0100c38c1102c0080000e010be0302b044050020000280e0100c08011014008000dc0280e03011014280020000280e01255030110140080000a0380403011014ab00200002912038040301107c008
  | 8, 1, 6 => 0xa03ae30100c044050020000280e0100c35411014008000000280e0101112057001c000280e0100c044d6034008000000880a0380403002015c003ac0e0100c044050e40080000a0380c044050a056002000001050280e0100c0140070000e0100c04405110390020003fc0a0380403011014008000220280e0100c0440501e0000291403804030020140080000a038041c40c014000b2000028df03804030111200080000a0380403005090390020000280e0100c02011014008
  | 8, 1, 7 => 0xa6f40e0100c045200020000280e0100c008d60140080000a038040301101534002000028d00380403011014008000c60280e0100c0440b0020000280e03011008050a00080000a0380401827044050020000280403011014561ec0080000a038c70100c0440d0020000280e0112c030110140080000a038042f80c044480020000280e19c041c40c0140080000a038040440502c570020000280e03011014280e40080000a038190100c0440b0020000000a0100c044d2158007
  | 8, 1, 8 => 0xc30280e3100c044050020000880a03804030050002c80000a0100c42811014560020000280e012e6030110140080000a038c70100c008050020000280e010be030110142980000a0100c0440502c560020000280e0100c044480008480000a038041b80c00805002000b940a03804030110140080000a038040840c044480020000280e030110f4050a000800000028040301112056001c000280e35c040301112000800000028590100c04405001c00b900a0380403011014008
  | 8, 1, 9 => 0xa038043100c014240020000280e0100c0440b0900080000a6f40e0100c0440d0020000000a03804030110141770000a0380c044050a2b90020000000a03811014570001c70000a0380403005034000b20000280e0100c044d20140080000a4500e0100c0440b0020000291203821030110140080000a03804030111e4480020002f00a038040440515c0080000e010710301101439002000028df0380c044050001c80000a038040458b014570020000280e31c0403124014008
  | 8, 1, 10 => 0xa038040301142c0d0020000280e0100c044480001a8000000280e0100c0080d001c000280e35c0c09c110140080000a038be03011014000720000280eba404030110140080000a038040301101400ba20000000a03804030113340070000a0380403011014db0020000292b16404030110140080000a35c2d0100c044050020000280e0100c0440d000078000eb0280e0100c044ad0020000280e012e7030110140080000a038d70100804405002000000220280e0100c0440b7
  | 8, 1, 11 => 0xa0380c044050001c2120000280e01011014e215c008000000280e0100c0145a001c00088dc0280e0100c0440580000a06404030110140001e0000280e0100c008050000780000a0100c0440515c560020000280e0100c044d602c008000000280e31c0c04405071c00028df0380403005090008000000280c0440515800071c000280e35c0c044050001c80000a6f40e0100c008050020002f00a0100c044051580080000a038040301101448002000028040301162c05158008
  | 8, 1, 12 => 0xa038042f80c014240020000880a03804030110145680000a37c0e03011014280020000280e0100c044055780080000a03804030110161a0020000280e31c040301102c008000220380403011014390020000280e0100c044056980080000a0380403011015860020000280e0301101428afc0080000aba80e0100c044050020000000a038041c4110340070000a038045640c044050020000000a038040142415c007000000280e0600c04405001c000000a0380403005000cc7
  | 8, 1, 13 => 0x39c220280e0100c015c000280403011014e21580080000a038040301101647002000bb40a03804030110140080000a038040301102d000020000280e28c0403011034008000160280e0100c044050020000000a03811014570a00070000a0380403006044480020000280e010b303011014008000000280e0100c04442001c0003804030110140d0e4008001b80280e0100c0440d0020000000a0100c104110140070000a03aec0100c04405002000bac0a0380403011014008
  | 8, 1, 14 => 0x280e030113c000071c000000a0380403011014007000000280e0106b04405001c000280e0100c014240008480000a039010100c0440b0020000880a0380403011008058000000280e0100c120000b1c000280e0100c0440593c0080000a038be03011014280020000280e01021030050900080000a0380c044050001a0720000000a0100c014241580070000a038040301102c00a7a0000280e35c04030050900080000a038040302b044050020000880a0380403011014398
  | 8, 1, 15 => 0xa03804030110163c0020000280e010e30440515c0080000a03804030110148c0020000380403011014390023a80000a038040200604405002000029bd038040301102c008000000280c044050a056001c000000a03804280110140070000a03804030051e4240020000280e35c0c044050a0008000220280e0100c0443d0160000280e0100c044050040080000a038040300502c000b20000284b0380403011014008000000280e010710f405001c000280ebb80403011014008
  | 8, 2, 0 => 0xa0380c01811014000720000380403011014440001a80000a0100c04405159af0020000280e0100c044050002980000a03804030050900006a0000280e01011014570021580000abc80e0100c044050020000280e0100c04405bc4008000dc0280e0100c0440d0020000280e0100c04405002f080000a8440e01011014570020000280e0100cbbc11014008000000280e0100c0080b001c000291203804030111200080000a0380c044050a0002120000280e0100c0440b000078
  | 8, 2, 1 => 0xa03804030110157b0020000280e012f403011014008000bc0280e0100c014000b200002804030e3044051580080000a0380403006044010020000280e0100c720111200080000a03af30100c044050020000280e19c21030110140080000a3400e01006044050020000280e0100c09c111200080000a0380403011034560020000291203804080110140080000a038044b40c044050020000280e064040440515c0080000a5d40e0100c044050020000280e4ac0403011014008
  | 8, 2, 2 => 0xa038040301112000072000028040840c0440502c0080000a0380403011034390020000280e010b703011014008000220280e010c4030110160000280e0100c014570002c800000038040301112039001c003700a0380403002014008000c60280e0101101457002000bd40a0380403011014008000000280e030050001c0b1c00000dc03804020110140070000a038040301101400a620000280e03011014280001a80000a0380403011016210020003ac0a0380403011014178
  | 8, 2, 3 => 0xa0380403006014240020000000a03804030111940070000a0380403011474480020000280e05404030110140080000a0640403011014560020000280e0100c0080515800800000029140100c0440b001c000280e0100c0142436800800000029120840c04405001c000280e0100c044020340080000a039330100c044050020000280e6f004030110140080000e0100c0440502c390020003840a03804030110140080000a0380403073044050020000280e0100c04405768008
  | 8, 2, 4 => 0xa0380404405090570020000280e0100c04405000cc80000a51c0e0100c044050020000000a038670311d0140070000a4500e01011014570020000280e010be044050002980000a03804030020143900200030c0a0380403011120008000eb0280e0600c044050020000880a37c0e0100c0440580000a0380403011110002120000280e01011014578b0008000c60280403011014560020000280e0100c046f60140080000a4480e03011014000720000280e0100c0443d034008
  | 8, 2, 5 => 0x280e030050a0000b1c000000e03011014390001c70000a0380403011be4050020000880a0380403011a040580000a03804030110149c0020000880a038042f80c0440580000a0380403011035840020002f00e0100c044050e40080000a0380c7201101400072000be00a03804030110140080000e0100c0458b014390020000280e0100c04405001d980000a0380c0181101428002000000220280e010110145770000a03af70100c044050020005000a0380403011014008
  | 8, 2, 6 => 0xa039c70100c044050020000002202804030110145670000a038046480c044050020000880a038d70100c0440580000a0100c04405090560020004940a03804030111200080000a03804044d60145700200039c220280e0100c044058000003180e0100c00805001c000280e0100c044480a00080000a4480e0100c01424002000029140100c04405158008002fa0280e0100c044050020000280e0100c014000683a8000dc0280e0100c0440b0020000380403011014570e4008
  | 8, 2, 7 => 0x280e0100c0441f001c000280e0100c04578120008000000280e0100c0449a001c000280e31c040440515c008000220280e0100c044052120000280e0100c0440b1580080000a03804030e0014390020000280e0100c044480002c8000000280e0100c11405001c000280e010c4030110340080000a038c20100c044050020003ac0a0380403011014008000220280e01021030110160000280e0100c04405a540080000a03804bec0c044050020000280e0100c04405110008
  | 8, 2, 8 => 0x38040300509039001c000280e0100c0454a02c0080000abf80e0100c044050020000280e19c04030111200080000a03804030e3014000b20000380403011014e20e40080000a038040301102c3900200003aa30100c044050e4008000220280e0100c044051e6000bf40a0380403011014008000c30280e03011014000720000280e0100c720050900080000a0380403027014240020000280e012fc030110140080000a4480e03011014280020000280e0100c4a411014008
  | 8, 2, 9 => 0x20f0280e0100c0440b0020000000e03011014280e40070000a0380403011014320020000000a0100c0440b0000770000a03804030110f40b002000028c70100c04405158008000000280e0101103457001c000880a03804030110141a8000000280e0100c10005001c000280e031c8044050a00080000a0380403005090000720000280e010c4030020140080000a03804030110080b002000028df03804030110340080000a0100c0440515909002000028040301135805158008
  | 8, 2, 10 => 0xac040e0100c0440500200a03804030080440502c009000c30280e0100c014240020000280e0100cb08020140080000a6f40e01011014570020004940a0380c044050001c80000a038041c40c044050020000380403011358050ec0080000a038042f80c0440d00200068c0a03804030110140080000a0380403011017000020000280e06404030050002c80000a03ae20100c044050020000280e0100c020111200080000a038045380c044050020000280e0100c04405bfc008
  | 8, 2, 11 => 0xa038040840c0440d002000029ae038040301101400800000028d00100604405001c000000a0100c0440d1580070000a038d70100c0440d0020000000a038040080515c007000220280e0124c03011016000c100a03804030110140080000a0380401811014000a6000c0c0a03804030110140080000a0380c044050001c0b20003180a03804030050002c80000a038040440515c0001e0000280ec0804030110140080000a03804030d504448002000028df0380403002014008
  | 8, 2, 12 => 0xa0380403011015200020000280ec1804030110140080000a6f40403011014560020003700a03804030a2014008000220280e0100c018110160000280e19c0c044050001c80000a038040330504405002000000c3038c4030110140070000a038042f80c0080500200003804030e3044050e40080000a3400e0100c044480020000280e0b404030110140080000a03804030110340021200030c0a0380c044050a0008001380880a03804030110160000280e0100cb1002014008
  | 8, 2, 13 => 0xa038040840c008050020004940e0100c0440511000800000028150100c04405001c000000a0100c008051580070000a038d70100c008050020000291403804030050002c8001250280e0100c014240020000295803804030110140080000a0380403c0c044050020000000a03804030112c40070000a0380403011034420020000280e010c40301102c0080000a0380403005090280020000280403011014560000780000a03804030111e40d002000028380380403011014008
  | 8, 2, 14 => 0xa03804030110140d0020000280e0100c008051e4008001250280e030110142800200002b080380403011014008000df038230100c044050020000280e0100c0440d0001a80000a0380403005092dd002000c1c0a0380403011014008000220280e0100c0440500200030c0a03867030110140080000a038040301101686002000038190100c044050e40080000a0380403002014002120000280e0100c044055740080000a0380c0201101400072000000220280e0100c0142c7
  | 8, 2, 15 => 0xa03804030020140006a000028d00380c044050001c80000a03804031230440b0020000000a03810030110140070000a03804030d6014000b20003ac0a0380403045014008000000280e0101102c57001c000880a4480e0100c0440580000a038040330a044050020000280e19c04030050900080000a0380c044050a0000b200002b0903804030110140080000a37c0e0100c0440b0020003180e0100c044050e40080000a03804030110140071a0000280e0301101428000dd8
  | 8, 3, 0 => 0xa038045640c044480020000280e0100c018110340080000a0380403011014008ea0002f00e0100c044050001a8001140380403011014390020000280e0100c45811014008000220280e0100c720110160000880a0380403027044058002b30880a03804030110160000280e31c04030050002c80030b0280e0100c044050020000280e0100c020050900080000a038100100c008050020000280e4ac0c044051e40080000a0386703011014280020000280e010be0301102c008
  | 8, 3, 1 => 0x280e0100c034000b1c000280403011014560020d8000000280e0100c044d2001c000280e0100c0440b000848000220280e0100c044050720000280e03008044050a00080010d0280e0100c044050020000000e0100c0ac110140070000a038040840c0440b0020003700a038040440515c008000000880e0100c044050e5c000280ec30040301101400800000028040301102c56001c000380403011014240e40080000a038d70100c0440b0020000280e0100c044054fc008
  | 8, 3, 2 => 0xa0380403011334570020000280e0100c01802014008000000280e0100c044db001c000280e0100c044050021f80000a03804030110147b0020000000a038040bc110140070000a03b0d0100c044050020004940a03804030111100080000a03804031d7044050020000280e0100c0440b1e4008000220280e0100c0451d0160000380403011014397d8008000bc0280e0100c0440506a0000280e01011014571580080000a3400e0100c01424002000029760380403011014008
  | 8, 3, 3 => 0xe31c0403011014390020000280e010110080515c0080000a038040301102c0006a0000291203804030110340080000a3400e03011014280020000000a03804030111200070000a03b0e0100c044050020000280e0100c0140001c2c80000a0380c04405120000720000280e01011014570e40080002230c0a03804030110160000280e0107103011268008000dc028040301101456002000029bd03804030050002c80000e0100c044d6014390020000280e0100c77011014008
  | 8, 3, 4 => 0xa03804030117a0050020000280403011014560e40080000a03804031c80440d0020000280e0100c044059a80080000a0380403011c40050020000280e0100c09c11034008000000280e0102004405001c000000a03804044052ac0070000a0395903011014000720000280e01071018110140080000a038040443d014570020000280e0100c428110140080000a6f40e19c04030050020000280e0100c0440502c0080000ac3c0e0100c04405002000028df0100c04405000078
  | 8, 3, 5 => 0xa0380403011034000720000880a03804030110142c8000220280e0100c04405512000028f903804030110140080000a0380403005120240020000280e4ac04030111200080000a0100c04402014560020000000e0100c0440d0e4007000000282d0100c04405001c000280e01011016a515c0080000e011ea0301101439002000089250280e0100c044058001250280e0100c1a8050020000291203804030020140080000a0380403011120000a60000880a0380403011014288
  | 8, 3, 6 => 0x280e0301101400071c000280e0100c044055500080000e0100c044050e40001e0000000a0381b030110140070000a0380403011017120020000286d03804030110140080000a03804031c8008050020000280e0100c0451d0340080000a0380c7201147c050020000280e0100c09c02014008001bd0380403011014390020000280e0100c04405003118000bc0280e0100c044050020000280e0100c0181102c0080000a0100c0443d0145600200061c0a0100c04405158008
  | 8, 3, 7 => 0xa0380403002014000720000280e01314030110140080000a03804310110145700200030c0a0380403011034008000000280e0100c04401001c000000a038040300b0002c70000a03804030110340059e0000280e0100c04405c4c0080000a039bc0100c044480020000000e0100c008050e40070000a0380402011014000a60000280e0100c0440515c008000220280e19c04030110160000280e01159030050900080000a6440e0100c044050020000280e03011014480a0008
  | 8, 3, 8 => 0xa4480e0100c0440b0020000280ea8c04030110140080000e06404030110140006a000029470380403011120008000ff0880a03804030110160000280e03011014000702980000a038230100c044050020000000a038042f811014297000220280e0100c020110160000280e5640c044050a00080000a03804030110154d0020000000a03804030112300070000a0380403315044050020000280e0100c0440597c008000000280e0100c07805001c000280e0100c044057d0008
  | 8, 3, 9 => 0x3804030e001439001c000280e0100c044052600080000a0380403011014f30020004940a03804030110340080000a0380403011034280020005f00e0100c044050e4008000000280e0100c01424001c000000a0380c0440521c007000dc0280e0100c014000b2000028043100c044051580080000ac5c0e0100c0440500200030c0a03804030020140080000a37c0e01011014570020000280e4ac0c044050001c8000000280e0100c014c5001c000280ec580403011014008
  | 8, 3, 10 => 0x38040301102c39001c000280e0100c044051540080000ac640e0100c044050020000000a010210301102c007000000280e0301101428001c000280e010be0440515c00800022028d003804030110160000280e0100c7201102c0080000a0380403011015a20020000280e0100c014560002c8000000280e35c2704405001c000280ec6004030110140080000a03804030270440b0020000280e0100c0440d0002c8002f50280e03011014000720000280e010113340515c008
  | 8, 3, 11 => 0xa03804084110145700200002804030060440500007800000028040440515c56001c000280e35c040440515c0080000a0392b0100c014240020000280e010be030113a80080000a038670100c0440d0020004940a03804030020140080000a03804030050e4000b20000280e0100c0440b0001c80000a0380403002014280020000280e0100c01424000298000eb0280e0100c044480020000280e0100c04444120008000000280e0301101400375c00028df0100c04405158008
  | 8, 3, 12 => 0xa3400e0d40c044050020003700e0100c044050e40080000a03804044051e4570020000280e0100c020110340080000a0392b03011014280020000280e0100c470110140080000a03804030e30440500200002b1a03804030110140080000a0380c044050a0000a6000028042f80c044051580080000a0380409c110140d00200002ab203804030110140080000a0380c044050a2f10020000280e0100c044050020b80000a03804030114740b0020000280e0101101457000848
  | 8, 3, 13 => 0xa038040440515c0006a00a038040300804405000079001c10280e0100c044050020000880a03804030110144880000e0100c04405158390020000280403011014560008480000a038040301101400856000028040840c044051580080000a038048480c04405002000028d70100c044051580080000a8440e0100c044050020000280e19c04030020140080000a0380403011358052120000280e0100c0f0110140080000a03804030110149400200030c0a038040301102c008
  | 8, 3, 14 => 0xa038040300509000332000c700a03804030110140080000a3400e0100c0440d0020003ac0a0380c044050001c80000a0100c044051e4560020000000a03804030050003a70000a03a6501011014570020000280e03011014440001c80000e0100c044050e6a20020000280e0100c020020140080000ac6c0e0100c044050020000280e01071030111200080000a038190100c04405002000000ff0280e03011014007001a30280e0100c04448002000028df0380403011014078
  | 8, 3, 15 => 0xe0100c0443d014390020000280403011014560001a80000a038040440515e60002000029e703804030110140080000a0100c04405ad8560020000280e010c4030050002c80000a038040301102c000b20000280e0100c044053a80080000e0100c04402014390020000000e0100f03011014007000f40280e0100c044050020004940a038040301102c008000220280e011590301101600030c0a0380403118014008000c60280e0100c044050020000280e0100c0440b0a0008
  | 8, 4, 0 => 0xa4500e0100c044050020003ac0a03804030050900080000a03804030110162c0020000280e0100c014440900080000a03804030116e4050020000280e19c040301102c0080000a0392b0100c044440020000280e010060440515c0080000a0380403011358002120005140a03804030110140080000a03b1d0100c04405002000028df038040307a0140080000a039f00100c04405002000028d003804030020140080000a03804031cc044050020000280e0100c04405000a48
  | 8, 4, 1 => 0x280e0107304405001c003ac0a0380c044050a00080000a0380403011034480020000280e0100c0201102c0080000a0380c044051102800200003804030e0044050e4008000000280e0100515c000b1c000280e1c40c044050001c80000e0100c044058ec390020000880a0380403011120008000000880a0380403011015c000000a038040306a0140070000a038040301102d220020000000a03804030110c80070000a038040313704405002000028df03804030050002c8
  | 8, 4, 2 => 0xa038045640c0440d0020000280e0100c044f00140080000a4480e01011014570020000280e0100c044486ec008000220280e0100c044050a600024c0a03804030110140080000a0380403011358050020000000a0100c044052600070000e010c403011014390020000280e0100c044050680780000a03b1e0100c04405002000029f803804030110140080000a038048d00c044050020000280403006044051580080000a0380403011015f60020000280e010be030050002c8
  | 8, 4, 3 => 0xa3400e0100c0440b0020000280e01008044050340080000a038c70100c044050020000280e0100c014000b0848000000280e0100c04520001c002f00a0540403011014008000000280e0d40c04405001c000280e0100c008051200080000a0380403011014001360000280e0106e030110140080000a038040840c014000b2000028df0387e03011014008000220280e4ac04030110160000000a0100c014560002c70000a038d70100c014000b20000280e01237030050002c8
  | 8, 4, 4 => 0x38040440515c39001c00029120100c044051580080000a0380c044050a3000020000280e0115903002014008000220280e0301101400072000001060280e030110140070000a03804030051e4000b20000280e011c80440515c008000df038040301101439002000c7c0a03804030110140080000a0380409c11014570020000012503804030111100070000a03804030111213f002000000bc03804030110141a70000a038041c40c01424002000038040301101439974008
  | 8, 4, 5 => 0xa0380403011034010020000280e0100c014000682c80000e010be0301101439002000028d003804044050340080000a0380cc2811014000720000280e0301101428c840080000a039010100c04405002000c800a0380403011014008000000280e0100c0440d001c000280e011ea030110140080000a0380c04405034000720000280e01011014577c40080000a038040440515c000720000280e0100c044050029e80000a03871030110142800200002b080380c044050001c8
  | 8, 4, 6 => 0xa0380403011014005de0000000a37c0403011014077000000280e4ac0c04479001c00038040840c044050e4008000c30280e01011014570020000280ec8c0403011014008000000100c0440515839001c00038d70100c044050e40080000a03804030110140001e0000280e0100c044050ec0080000a6f40e0100c044050020000280e0100c0440b36c0080000a03804033220440500200002804031c8044051580080000a0100c09c11014560020000280e010114740515c008
  | 8, 4, 7 => 0x220280e03011014280020000380403011014790e40080000a0100c0451d014560020000000a03804030114fc0070000a0380403005034240020000280e4ac04030110340080000a03804030110150b0020000000a03804031240140070000a0380403011034000a60000380403011014390008480000a038040301102c480020000000a0380403002014007000220280e0100c014240020000280403011014560001c8000000280e0301147c05001c000280e2f80c0a811014008
  | 8, 4, 8 => 0xa0380403011035da0020000380403011014390001a8001250280e010110145700200002a4e03804030110140080000a0380403002014000a60000280e030110140d0a00080000a038040440515c280020000280e0100c044050003f8000223ac0a03804030110160002f00a038040bc11014008000220280e0100c0440511200030c0a0100c044051580080000a038040440515d020020000280e0100c018050002c80000a038045640c0440b0020000280e0100c04405003248
  | 8, 4, 9 => 0xa03804564110140d0020000280e0100c0444815c0080000a039c20100c044050020000280e28c04030110140080000a03b250100c044050020000000a0380c044480001c7000000280e0100c38005001c00038041c40f03011014008001b80280e0100c044050020002f00a0380403011120008000eb0280e01073044050020000280e0112e030110140080000a038040440515c000b20000280e0100c0458b1200080000a0392b0100c008050020000297c0380403011014008
  | 8, 4, 10 => 0x220280e01071030110160003fc220280e030110140080000a0395f0100c044050020000280e0100c044050020d80000a0102103006044050020000280403011014560002c80000a038040301102c010020000291203804030050002c80000e0100c0461b014390020004940a0100c04405158008000000280e0100c0440b001c000280e19c040440515c0080000a0100c044050a0560020000280e030110140b0001c8002800280e0100c044050020000000e08c0403011014007
  | 8, 4, 11 => 0xa19c0403011014560020000280e0100c04405ca80080000a03804ca40c04405002000028d003804030112500080000a038040301101400ca20000280e0100c720050002c8000000280e0100c12024001c000280e0100c04405b6c0080000a0380499c0c044050020000280e0100c09c050002c8000000280e0101303005001c000280e0100c044e21200080000a038040201101457002000c9c0a03804030110140080000a0380403326044050020000380403006044050e4008
  | 8, 4, 12 => 0xa03804030050001c0b2000cac0a03804030110140080000a038040300502c240020003ac0a0380403011034008002d40280e0100c014000b20002f00a0380c044050001c8000000280e0100c46005001c000000e0100c014390002c70000a0392b0100c0440b0020000280e0100c044440340080000a0380403011120f30020000280e0301162c050001c8000bc0280e06c0c044050020003700a03804030110140080000a038040301102c000a60000280e8cc0403011014008
  | 8, 4, 13 => 0xa0380404405034000a60004480e0100c044050e40080000a0380c0440502c280020000280ec500c044050001c80000a3400e010110145700200002b2d03804030110140080000a0100c02011014560020000280e0100c01424cb00080000a0380403011014560020002f00a038040301e0140080000a0380403011014ad0020000280e03011014570001c8000000280e0301112028001c0074c0a03804030110140080000a0380403011121a20020000280e0100c38c05388008
  | 8, 4, 14 => 0x280e0300509000071c00028d00100c044051580080000a5840e0100c044050020000380403027044050e4008000220280e0100c044050360000280e0100c38c111200080000a0380c044053880007200061c0a0380403011014008000bc0280e0100c0142400200030c0a03804030050002c80000a03804030110154a0020003ac0a0640403011014008000eb0280e0100c008050020000280e0100c044050e40080000a038040300201444002000000e70280e0100c014007
  | 8, 4, 15 => 0xa0380403011016a50020000280e0100c014280002c80000e0100c044050e4000720000000a03804044cd15c007000000280e0100c28805001c002f00a0380c044050a00080000a03804030118a8050020000000a03804030113cc0070000a0380403005091f40020000280e0301162c050a00080032e0280e0100c044050020000280e01071030110340080020f0280e0100c044050020000000e0100c020020140070000a03804030050905700200003804031c8044050e4008
  | 8, 5, 0 => 0x4940a03804030050002c8
  | 9, 0, 0 => 0xe0100c044050e40070280e0100c720110140080280e0100c09c110140080291203804030110140080000a03804030050002c70280e0100c018110140080280e0100c044050001a80280e0100c044051e40080280e0100c044050008480280e01021030110140080000a0100c044051580070280e35c04030110140080280e010be030110140080000a038040440515c007028df03804030110140080280e010c403011014008
  | 9, 0, 1 => 0x3ac0a03804030110140080280e0100c044051100080280e4ac04030110140080280e0100c044050002980000a03804030110140070280e01159030110140080280e0100c04405120008028d003804030110140080280e0100c020110140080280e19c04030110140080280e0100c044050002c84940a03804030110140080280e0100c044050a000830c0a03804030110140080280e0100c0451d0140080280e0100c044050001c8
  | 9, 0, 2 => 0x291403804030110140083180a03804030110140080280e06404030110140080280e0100c38c110140080000a0380c044050a00070000a03804030050900070280e0100c044053880080280e0100c0440515c0080000a0380c044050001c72f00a03804030110140080280e0100c0458b0140080280e0100c0440502c0080000a03804030111200070280e0100c044050340080880a03804030110140080280e0107103011014008
  | 9, 0, 3 => 0x280e0100c0443d0140080280e0100c044020140080280e0100c044050e40080280e0100c044051580083700a03804030110140080000a038040301102c0070000a03804030020140070280e0100c04405000078029bd03804030110140080000a03804030110340070280e31c04030110140080280e0100c044d6014008000220280e0100c0440570280e0100c04405090008
  | 10, 0, 0 => 0xa0380403011014007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 94
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0007ffc0000000000000001c0000f8000000781c0000fc3c738e40e6cccb60d86ed6db57807e00001fff81ff80ff03ff0ff03e7ffc00003c0e1f9e00000000000000000671bb8fb0000000000000000000000001b07fffffffffffffe00000000000
  | 0, 1 => 0xe003e000000003f8fdfff8001fe000fff800007fffc000fffc000e0000cc03400006c69b07f001f3e01fe079e070fcf3f0f1c000039800000361a0006d5ffffff000000007fffffff000000000000ff000fff77ff7ff87001f000000001e070fcf0000
  | 0, 2 => 0xffffffffc000000000000000000000fffffffffffffffffffffc001fff00000ffff800000000000000000001ff800003fff0000073e3ffceff8ddffdff9800000000000007fe03f00ffc000001cf8f0f3bce3771f7c66007e00001fff81ffeeffefff0
  | 0, 3 => 0x1ce00039b33200361bb406d5e00000e7c7879de71bb8fb0003fc0fe307f0f04ce08f189c61807e00001fff800000000000000fc00003fff03ff01fe00001fffff00000000000000000003fc00000000000ffff8000000007e0000000001ff80ff03ff0
  | 0, 4 => 0x3fc003c001f807e0000000ffffffff80003ffffffc700000e6000000d868001b57fffffc60e1e18863911c10733fffff800000003fffe000000000000000000007ffffffffffc0000000000000ffc00001ff8700003e01fe001e070fc03f0f
  | 0, 5 => 0xe003e7c03fc0f3c0e1f9e00000000000000000671b8000000380001f0000000fff80001fff8000039f1e1e7600000000000fffff800000003c0e1f9e000001f800007ffe078003f00fc03800f9f00ff03c000000000007f81ffffe0007e007f00fc00f
  | 0, 6 => 0xfc07ffc000ffff01fe0001e00000ffffffff80000000000000000000ff000ffc07e01ff87f81f000000001fffffffc000000380003fc0d00001b1a6c1e39c720736665b06c376b60000000f8000ff03c00007e79b07807000001ff901ff80fe03ff0
  | 0, 7 => 0xff03e7ffffc0f000000000000000000007f80000000000000000001c00f0038c0307071c060001c0001fe069e000fcd3f0ffffff800000000361bb5b0000000000000000000000000000000001ffffffff00000001fffff81f000000001fffffcf0000
  | 0, 8 => 0x3e00033c0d00001b9a6c1e0007c0006601a00003f3cd83c00001cf800000ce3771f7c660e71c8000000001b0ddad8000fffff839b332d800000000001fff8ffff99fe5ffffc9cb27c3fc001fff00000f0380001f878000039f1e1e778060e0e380c
  | 0, 9 => 0xff0007ffc00000361a0000001c7c0df8ce664486dcb689da83800f9ff8fff3f00000000000018fc4033986ea0482d9d765fff03e7ffc00003fffff9e7ffffffff0000000006c3400000007fffe0fffffff0fc7fffe078718e37e3266693e4f22524950
  | 0, 10 => 0x1ffc183fc03f0c3f1e06181e001fff0007ffff80003fff00007ff07ffffffff0fc78187ffff1ffffe33fffffe4f2fffc950000000003fc00000000006c1e000000007f80078003f00fc3c7ff07f00ff03c0fc78187f87ff8003ffe000000000fffc000
  | 0, 11 => 0x3fc003c001f807e0000000e7c7879dff1bbffbe33073fe40e6ffff600000000000007e00001fff800000000360f000000003fc003ff000007fe1fffffffffffff98e44704fffc700000e600000ffc68001ffff001f01fe01f87e070fcf00f0
  | 0, 12 => 0xfc073e3fffefffddffdfff839c72f8c999a486c376b62540038e0000cccb40d806d69b57800003fffffffffffffffc0001f00183fffc00fc01ff81fe01ffffffff807ff801fc0ff003c000e0000ff03400007e69b078000039f1ffe77ffeeffefffc
  | 0, 13 => 0xffffffc000000001fffffffc007cf807f81e7f1fbffffc3ffc001fff00000fffff1f7fff8001f0001fe0780000d8d360fe003e0003300d3c0e1f9e6c1e0000007060619671bb8fbc230000000000000000000001b07800000001ffe01ff80ff03ff0
  | 0, 14 => 0x1c000039800000361a000000001fffe7c07862671b8704e33000000000ff000fe377ff7f8000000000000001fc6effec000e003e7c0000003c0e1f9e7e1ffff83fff807e1ffffc0c327c3800f9ff8fff3ffe3f7ffffe7f001f3e0000001e070fcf0000
  | 0, 15 => 0x1ffff83ffffffc001ffff800001f800007ffe07fe00000ffc3fc001fff00000f0380000000007ffc001ffffe0000ffff60f0003e0003fc0f00001f9e000000000e7c7879de71b8000e33003800000ccc800d806d01b50007e000000000000000000000
  | 1, 0 => 0xfc00003fff003601b406d41c7c72f8ce665b793cb6b62543800f800000000f0387e780000e71c81cd9996c00000000000000000003300000001b006c1fc1f83f80007e1f81c00c3fc3ffc000000fffffffff80000000e71c81cd9996de4f22524950
  | 1, 1 => 0xfffff800000003c0e000000003ff83e03f807c60f87838e0f003f00000fffc0ffc07f81fff8e71c8001980681b0ddadb60fe003e7003c00e3c0e1f9e701800000e7c0000000000000000000001cf8fff3b00000000000718e341cd9996de4f225276af
  | 1, 2 => 0x1ffff83fc03ffc3f1e07f81e001f800007ffe0001fc03f003ffff1ffff00fcbffff93964f80e01c01cd980681b0dd8d36af00fff8003fffffffffffffffe3ff8307f807e1f81c3f3cfc3ff381dfe633c8afdbe93144d00000039f1e1e7663911c10733
  | 1, 3 => 0x3ffddc7dffe1c638d1f0e1e391e2731b2c67003ffe000fffff00007ffffff807ffffffffffe0000fffffff000380003300d03019b5b6c1e000700706661b060336b6da3c00000000ffffffffffffffffff8003ffe000001b0d00036af
  | 1, 4 => 0x3000c338ddc7de01800000e7c7ff9df8003f00fc0000001cf8fff3bce3771f7c667fffffe01fe0780000000000000ff80003fffd3ff01ffa7ffe00000e007801c671bb8fbe030000003070f0c4ce3771f6399f001f3e01fe079e0700003f0f
  | 1, 5 => 0xe31c6fc64ccd24361bb5b6d5e3e07c07fff81e07e3ff3c03c0738e40e6000000d86ed6db57fffffc0000000000000003fffe003e7c03fc0f00001b1a6c1ffe07cffffff9f800000000003800f9f00ff03c0fc78186078000000000000001b0000036af
  | 1, 6 => 0xfce3f000000003f6fbfdf0000000000007ff807f003fc0ff0003ffe000fffffffff8001ffffe71f800000001ff7ffffc000e003e73e3c3ceff8fdffff1983ff83ffffffff80e04000fffc738e40e6cccb60d868001b578001fc0000007fff8000ffff0
  | 1, 7 => 0xfc00003fff000001b006c01ffffffffffffff81c3f3cfc3c738e40e6c0c320d86ed6db57fffffffffffffffffffffc00000fc00003fffc3ff01ff87ff9c638df8cffffff93c894925407071a0e6333490d869293b57fffffc60e0018803910010033
  | 1, 8 => 0xffffffffffffffff01fe07fe1fffffe7c7879dffffffffe33000001cf8f0f3b0c066165846007e0000000001ff80ff00000fffff8003fff03fffffffffe001f80000000007ffbbffb0003fc001fff00000ffff9293fff8e00001cd980001b0dd8036af
  | 1, 9 => 0x1ce39039b332d8361b8596d5e3ff8307f807e1ffffc9cb27c07ffe60ffccff70fc7edefb7ffffffc60e1e1880000000000000fc00003fff033801c6000003e00007f8000007e3c000dbfc7ff060ff00fc30d8681040500e7e001cdfff801b0d00036af
  | 1, 10 => 0xe0ffe7c03ffff3ffe1ffe7ffffffffffffffff86c376b6dabf8c71bff9f3f7bfe7f73f7cee0000038306061384622124840fffff8c1c3c31006023020c4639fff0737ffff86c37fffdabc7ff060fffffff0fc781860787f81f3ffffe079fffffcf3fff
  | 1, 11 => 0xfffffffffffffffffe0007ffe39c7207fe67fb86c376b6dbfffc0fffff0003f000000000007fffffe01fe079fffffffff0fe3ffffc67fffffc9e5fff92a1fffff0000000018e447040000038e4000cccb600006d6db07fffffc00000001fffffffc000
  | 1, 12 => 0x73e3c3cefffffffffffffffff1838000018e447041ccffc001fff0000000000001b07f001f3e01fe001e070fcf3f0f1ce3973fbf3eff3edff7ffdde0000007060619060330b2c233ffffe0e6cccb6fffffffe000000003ffffffff9c6ee3effff
  | 1, 13 => 0xe01c67c00ccd23c9e04a412a000000ffff879de71bb8fbfffc00001cf8f0f3bce3771f7ffff00003e0000001e0700003f0fffffffffc00003ffffffffffe39c720736665b00003634d83c00001cf8f0f3bffffffffc660e71c81cdfffec1b0ddadbfff
  | 1, 14 => 0xfc1800003f0c0000061800000000e7f7e7dfe71bb8fbfbbc00001cf8f0f3bce3771f7f678ffe0c1fe01f87fffffffffffe30007c6400003c9e400012a001f800007ffe07ffbbffbfff3800f9ff8ff03cfe3f7e79fe78e7fc81cdfffec1b0ddadb6af
  | 1, 15 => 0xfc00003fff03ffffffffffe39c720736664006c376b6dabf800f9f00ff03cf0386c69f87fffffffffffffe00000000000e003e7c03fc0f300c1c1c701839c720000000006c376b6d83ffc0e1fffcc034ffffec69fff807e00001fff8000000000000
  | 2, 0 => 0x1cff9039bfffd8361bffb6d5ffe07ffff8001fffffffffffffffffe3070f0c4fffffffffff800003801fe071e060fce3f0cff03ffffc000fc001a01b001e01f80000007e007e000c003c073f000e6fffc0ffc6ff81fff800000000000001b0000036a0
  | 2, 1 => 0xfffc0000000003ffffffd8001fffff00000000000036340003ffffff0000000fffffffff8780000000000001e000fc00000fffffffffffffc0001b1a6c1e01fffe7c7ffffe71bbfffe33000000000f0f3b000071f60000ffe0c1fe01f861f8f030c000
  | 2, 2 => 0x3fc000000000000003ff83e7ff87fde7fbf8fbe3f0000000f800f030e0701860607ff1cbfff9996dffffdadbfffe003e7c03fc0f3c0e1f9e7e1ffff80ffffffe07fffffc0fffffffffffffffffffff8000000007e0c001fff87ff80ff0fff0
  | 2, 3 => 0xfc00003fff033801c607181c007cf807f81e7ffc3f3cfffc00000000f0f00ce007181c600001c39f1f9e7f9c6efbffecf000000003000c000018186019ffffffffff81e000000000003ffffe00000000fffffffe4a8000000001e1e019c6ee3ef8c0
  | 2, 4 => 0x3e003c0f38ddc7d81800000007000000671bb8fbc233ffffe0e6cccb6ffffffffb578000039f1e1e779c00e3038c01c00073fbc3cef3edfc7dfdde000000700000006030000c23003f00000fffc000007f800000e00001cd818641b0dc2cb6af
  | 2, 5 => 0xe003e7c03c00e3c0e1f9e7e1ffe07cfffff81e781c3f3cfc3f83ffff00ffffff0387ffff87fe71fbffdfff7fff7ffffffef1cff9039bfffdbff1bffb7ffe00000ffffffff80000000ffffffffffffffffff0380001f87fffffc00000001ffffff00000
  | 2, 6 => 0x3c0e1f9e7e1e00000ffc7ff9f80000000ff3c03fe0000ffff400006c69b07818e040320068204820104050e0ffe000000003ffe1ffe000001c700006665a00003634d83c7f8e40ffcccb60fc7ed6db7f800000001e1e019c6ee3ec000
  | 2, 7 => 0xe00067c00cc023c0e04841201c007cf8c7f99ef91cbf7dfd3f800f9c00fc03cf0387e79f07fffe3fffe01f961fff032c0f0000380003300d0361bb5b6d5e01c00000666407fe03680ffc38c001f1930309f27910924a87001f3e01fe079fffffffffff
  | 2, 8 => 0xff1c6fffcccd27fffe4a4fffe3ff8307f807e187e3c00003c0738e40e6cccb6fffffffffff800000000000001b0ddadb6af1c000039800000361b8596d5ffe000fff800007ffc0000fffc00001ff9f3f7bce3771f7cee7ffffc1fe01f87fffffffc0f0
  | 2, 9 => 0x1ce390003300d00001b1a6c1ff807cff37f81e7edf7f3cfebf8c71a3010304030480200088718e37e0066011e4f225249001c038039b300d00001b1a6c1ffffffffffffff86c34000dabc00001cf8f0f3bc23110924207ffffffffffffe00000000000
  | 2, 10 => 0x380383330d80001b1a6c1e00000e7c7879dfffff8fbfffc03f00000fffc0ce3771f600000000000000000007f00fc00f00000000000003fffffff8001fffff18387862180407041c0c03f00000ffffbffc07ff7ff80000039f1e1e779f6ffbffeef
  | 2, 11 => 0xe0fc07c03fff03ffe1fe07ffe3ff830038006000e0400000c00071a00033349000012920000001c0000000000000d8d360fe00387c03fc0d3c0e1f9a7e1e00000e7c7879d80003030c033f38fdfe6ffcbefdbeff7dfd7fff1cbffe00001ffffdadbfff
  | 2, 12 => 0x380003300d00000000000001ff20007fffb00003ff6000003800000ccc800d806d01b57fffffc60e1e18800111c1000300fc00003fff03ffe1ffe7ffe000700006601a00000000d83ffc0f9fffff03cffff8001fff8e71c01cd999681b0ddad36af
  | 2, 13 => 0xff03e7ffc000f000fe01e001e000700706601a06033634da3c00001cf8f0f3bffc00001ff8000003ffffffffe4f22527fff0000073e3c3cef38ddffff199c600df8c80004f93c89492540000e0000cc0340d806c69b578000039f1e1e77fc7efffffcf
  | 2, 14 => 0xe31c6fc64ccd2400000000001ffc72fffe665b7fffc000fffffc0f9ffffff3ffffffffffffff80001cc00001ffff0003fff000007fffffffc00000007ffe3ff8307f807e187e3c0c3dbfc03f00000fffffffc07f81ff80ffe0c1fe000001f8f030c0f0
  | 2, 15 => 0xfc073e3fffec00000000001c007cf807f81e781c3f3c2400738040e600c820d868105b57ff8003ffffffffffff0003fff000007ffc0000000000007ffe39c000736665906c376b2dabc0000000000000fffffffffffffffffffffffffe4f22524950
  | 3, 0 => 0xfffff8003ffffffffffff800001fff0000000000003fff000000001ffff0f3fce3771f7c67800000001980000000d80360000000000000003c9e44a492a1fffff0737fffb000000000003fc001fff00000ffff8001b57ff8003e0000001ffff0003fff
  | 3, 1 => 0x73e3c3cefffddc7dfff801f800007ffe07ffcbfc9ffc3fc001fff00000ffff8001f878e00001cd818001b0dc2036af0000073e00000338dc000719801fff00007862000007040003800f800000000f0387e79b07ff8003ffe00001fc7e0003fcf
  | 3, 2 => 0xe3ffffc64fcf37c9e47a692a001f800007ffe07fffffc0fffc738e40e6000000d86ed6c0007f8003ffe00001ffff00009f01c00073f800003ffde0007fffc007cf807ff9e7f1c3ffcff3ffc001fffc0c32ffffe165fff8001c01cd9996c0000d8d36af
  | 3, 3 => 0xfff8003ffffc0001b5b0000000000006001800003030d83ffc001fff00000ffff8001c660fffcc1ff99fee1b0ddadb6afffffffffc00003fffffff800039ff3073667fb86c376f7dabc00000000f0f3bce3771f6000700003ff000001fffe0003fff
  | 3, 4 => 0xff006fffc00027fffe004fffe000000000000018e447041ccffc0fffff0003f000880080078e7fc800000001ffeffffc000ffffffc64ccd27fffffff92a1c638d00000000793c8949000000001ffffffff00000001b57800003fffffffffffffffffff
  | 3, 5 => 0xfc00003fff000001fe00001ffc7efffffe5f7fffffbefffc738e4000cc0340d86ed6c00071fe37e33fff93e4f22524950e303e7c67fc0f3c9e5f9e7ebe39c720736665b06c376b6c233800f9f0000000f0380001f878e00001cd818641b0d00036af
  | 3, 6 => 0xfffff801c00303fffffff8060000000700000006030000da3f800f9f00ff03c00000001b078e71c81cd9996c1b0dd8d36af00fc00003fff03ff1bffb7ffffe000fffff8007fffff00ffff80001f0000000f0387e01f87f18e37e3266693ffff272c9f0
  | 3, 7 => 0x301985900003fff30736665b07e3f6f7dabffc001ffff0f3bfffff1f7ffff1fe37e33fff93fff2ff27ff0001c00000ccd03c9004a012a000070e007f81e78183f3cfc3fffffe0e6cccb60d86ed6db57fffffc00198069ffffffff60f
  | 3, 8 => 0xfff8003fffffff01fffffe1f9c7eff37fe5f00000000000073f040e600fc20fc681840780e71c81cd9996c1b0d0000000e003e7c03fc0f3c0e1f807e1e00000e7c000007ffb8000fff3fc001fff00000ffffffffffff00003e0000001e0700000900
  | 3, 9 => 0x1c038039b300d0361a0006d5e01f800007ffe007e000c003c3800f8000ff034f0387e79f87ffffffffffffffe070fcf0000ff0007ffc00003fffe0007fe1c7ffff8cfffff801cbfff000000001cf8f0f3bce3ff1ffc67ffffffffffffff9c6ee3ef8cc
  | 3, 10 => 0xe003e7fe3ffcff38ddc7df199c0000f807f800781c0000fc3c738fe0e6cccbf0d86ed7fb578ffe001fe01f801f8f03000f0ffffffc03fc0f3fffffff800039c720736665b06c37fffdabc000000000000000000001fff8000039f1e1e76000000038cc
  | 3, 11 => 0x380003300d3c001f9a6c1ffffff1838786218e440001ccc03800000ffc80fd807f01fd07001f0001fe001e070fcf3f00fffff800000003ffffb5b00000007000000000000036340003fff01ffffffc000000000000718e37e3200001e4f22524950
  | 3, 12 => 0xfffc0000000003fffffe0000001f800007ffe07fffffffffc0738000e6ccc800d868001b57f18e37ffe67f97e4f225249f0fffff8c1c3c310c7003800e6001ffc0007fffe00003ffc0003ffffffffffffffffffffe4f8007ffc001fffffe4f2fffc950
  | 3, 13 => 0x380003300d00001b1a000000000ffc7ff9fe71bb8fbff3c0000000000000fff771f60007001f3e01fe079e070fcf3f0000fc00003fff03ff23fe27fe7c007cfffffffff81c3f3cfffc700000e6c00300d86e061b57fe71fbfcdff97c1b0ddadb6af
  | 3, 14 => 0x7fffffffc3f1e061fffe00000f807f81e00000000fc3fffffffffcccb6000000000007001f06001e00860101c1070300e380383332d83619b5b6d5ffff80fffffffd800000000000738040e600c820d86810405000000000000001ffff0003fff
  | 3, 15 => 0xff0007ffc00003fffe061fffe000700006661a060036b4da3f800f8000cc03400006c69b078ff1cc1ff9996e1b0fdadf6af1c038039800000361bb1a6d5fc007ff807f81ff81c3f3ffc3c00001cf8f0f3b0c0600018467fffffffe00001ffff0003fff
  | 4, 0 => 0x3fc03f0c000000001e0380000730000006c376b6dabf8c71bf1933349f2797ffe4a8700003e01fe071e070fce3f0fff0007ffc00003ff1a0007ffe0000000000000601838380000738e40e6cccb60d86ed6db578e71c81cd9996c1b0dda036af
  | 4, 1 => 0xfffff839800003fffffffed5fc007cf807f81e793cbf7dfd7c03ffe000fffff000000000007f8003ffe000019f6f0003eefe003e000000000000000000003ff8307f807e187e3c0c3ffff800f9f00ffffff0387e79f87ff8003ffe00001ffff0003fff
  | 4, 2 => 0xffffffc03ffff00000000000039ff2e7f7ffff8000000000007ff060ff00fc3000000000000e01c01cd9986c1b0ddadb6affc0007f9800003fffa0007ffff9c7eff37fe5f781c3f3cfc3ffff07fff00fc3ffff8187fff800000000000019c6ee3ef8cc
  | 4, 3 => 0xe0ffe7c03ffff00000000000001f800007ffe000000000ffc073ffe0e6fffff0d86ed6db578ffe0c1fe01f861f8ffffc0f01ce397fffffffc361bb5b7ffe000000736665b00000000dabfffffe0000f0c031c88e083980000001c181864180cc2cb68f
  | 4, 4 => 0x1ce3903fb33edc3e1fb7beddffe07ffff8001fe71ff8ff003c00001ffffffff00000001f878e71c8001999681b0ddadb6afe31fffc64ccdffc9e44bf92a1c7f8ff8c99fe5f93c89cb2543fc0fe30700004000880080018e71c81cd9996c1b00dad36af
  | 4, 5 => 0xe003e7c03ffff3c0e1f9e7ffe380000000000006c34000d83c7ff060e600c820fc781860500f80001fe000001f8f00000f01ce3f039bff2f8361bfdf6d5fffc72fffe665b06c376b6dabfffffe00000000fffffe780000000039f1e1e779f6ee3efeec
  | 4, 6 => 0xe003e7fe3ffcffc0e1f9e7e1ffe003fff80001ffffc003fffc738e40e6cccb6ffc6ed6dffff071f3e01ff979fb70fef3faf1cff9000000003ff1bffb0001c1ffc000000007fffbfff000000001cfff0ffbce3771f7c7e7ff003fff99901ffffda03fff
  | 4, 7 => 0xe31c6fc64ccd27c0e0484120000000e7c7879dfffbbffbfff073fe40e6ccff60fc6ededb7f8001fc0000007e000000fc000fffffffffffffc00000007ffe00000ffffffff80000000000003ffe000fffff00007e780000e7ffc1cd9996c1b0dffff6af
  | 4, 8 => 0xe390003332d80001b5b000000000f8c999a4800000002543ffffe00000000cfb7fdfe0000000039f1e1e77fcfee7ef9dc1ce39039bf3efc361bf7fed5fc638df8c999a4f93c8949ffffffffe00000000fffffffe0007f8003ffe000019c6e00038cc
  | 4, 9 => 0xe31c6fffffffffc9e44a4fffffe07cf807f81e7fffff3cfc3fffffe00000000fffff1f600000000000000001ff80ff03ff0000007ffffffff38ddc7df19801f800007ffe07fe03fffffc000001cf8f0f3b000071f60000000039f1e1e779fefe3ef8fc
  | 4, 10 => 0x1ce39039800000361a0006d5fc007cf807f81e60183e3cf83fffffff00ff03cf0387e79f87807e00001fff81ff80ff03fff1ce39039b332d8361bb5b6c1ffe000ffff879d800000000003ffffe00000000fdbeff7c0007ffffc00000001ff8dffd8000
  | 4, 11 => 0x1c000000000000361a0000000380000736665b06c34000dabc00001cf8f0f3b00000001c667ffffc00000001fff0fff00001ce39039bffffc361bb5b6d5ffffff000000007f1fbfff0003800f9f00ff03c00006c680000f800c1fe00006000f000c000
  | 4, 12 => 0xe31fefc67fcdf7c9e5fbefebe00000e7c7879d8000000000007ff060fffffc3ffc7ff87ff87001f3e01fe079e070fcf3fff00fc00003fff03ff1ffe1ffe1c638df8c999a4f93c89490000738000e6000000d86ed01b578ffe0c000000001f8f030c000
  | 4, 13 => 0xe0ffe7fe3ffffc00000000001fffffffffffe0000000000003fc0fffff0003f003f80000078000039f1fffff9c6ee3ef8cce003e0003300d3c0e1f9e0001fffffffffffff86c376b60003ffffe00000000fffffffe0787001f3e01fe079e070e0e3f0f
  | 4, 14 => 0xff03ffffc0000000fe01f801e000000000000007e3c0c303c07fffe0fffffff0fc7ffffb7ffe71f81cd9996dfb7dfefb6af1c0380003300d0361bb1a6c1ffe07ffff8001f801b803b0033ffffe0060c08431c88e08311807e00001fff81e4802500950
  | 4, 15 => 0xe003e7c03fc0f3c001f807e01c007cf807f81e781c00000000738e40e6cccb60d86ed6dffff18033e3266011e4f22420950e003e7c03fc0f3c0e1ffffe1fc000cf8c19984f91c89492503ffffe3070f0c431c88e080000e71c81cd9996c1b0ddadb6a0
  | 5, 0 => 0x1ce39039b332d83f1fb7bedfe00000fff8001f80000000003ffc00000000000ffff8001ff80fffcc1cf999ec1b8ddadb6bfff1c7fffcccd2fc9fe4a592a00000018387862000000001ccc0000000000000ce3771f7c66718e37e3266693fffffffffff
  | 5, 1 => 0xfff8003ffffc0001fff8001fe07ffff8001f801fc03f0003f38fdf00ff03cfdbeff7df87fff1cbfff9996c000000000001ffc1fffccff2c3f1e06193e1fe000fff800007fe00000ffc003ffe000fffff0fc7fffe078000000000000000000fffc000
  | 5, 2 => 0xe003e7c67fcdf7c0e1f9e7ebe39c720706661b06c376b6da3f8c01bf1900009003900120007ffffc0000000000000000000e003e7c03fc0f3c0e1f9e7019fffffffff879d800000000003fc001fff00000fdbe8001fd78e71c81cd980681b0ddadb6af
  | 5, 3 => 0x73e3c3cec381c061818038000073000000000000000000000000000000fffffffffff8e71c81cdff96dfb0dfedbfaf000007060c0c2738ddc7d9081c007cf807ff9ff81c3ffffc3f800f9fe0ffc3efc3e7f7dfc78e71cb9fdf9f7e00000000000
  | 5, 4 => 0xe31c07c64ccd03c9e44a012a1c007cf806601a781c3f3cfc3ffffffffffffff0fc781860787ffffc6001e00863911c1070300fc07ffffffffff01fe07ffe000000007ffe000000000ffc0700000e60000000000001b07fffe3fe3e66793e7f32524970
  | 5, 5 => 0x3ffffc0000000000000000e7c7e79de71bbefbfb33800f9f00ff03cf0007e69f87f18e37e3266693e4f20000950e003e7c03fc0f3c0e1f9e6c1fc607df8cff81ef81cbf3dfc3c038e0000cc0340d806d69b078e71c81cd9996c0000d8d0000
  | 5, 6 => 0xff03ffffc000fc00e001e001ffffffffffffff80003fff0000738e40e6cccb60c066d6db47807e00001fff801b0000036a0fffff800000003ffffffffffe00000000000007fffffff000073ffe0e6cfcf60d86ef6db578000039f1ffff79c6ee3efffc
  | 5, 7 => 0xff03f80000000000fe01f8001fffff000000007fe03fc00003fc001ffff0f3bffff8001fff8e71cb9fdf9f7e1b0ddadb6af00e0073e3f3eef3eddf7dfdd839c720736665b060330b2c230700e40e6000360006806c0078e71c81cd9996c0000000360f
  | 5, 8 => 0xe0000000000003c0e00000001fff80fffffffdfffffffbfffffffffcfefcfbffffffffff77ffffffffffffff9c6ee3ec000e0ffe7fe3ffffffffdffffffe39c720736665b67dbfeffdabc000e1c00fc03cc0307c79f078e71c8000000019f6ffbfc000
  | 5, 9 => 0x1ce39739bf32fb36dbf5f7d5ffe000ffff879de71bb8fbe33380001ff800000fe3f0001fe7ffffffffffffff8060e0e380c1ce390383030c8361bb5b6119c0000f807801c781c3838fc3fffffe00000000ffffffffff87fffff9f1e1e779c6ee3ef8cc
  | 5, 10 => 0xe0ffe7c03fc0f3ffe1ffe7e1e39c720736665b06c03680da80738e5cfecccb6cfb7ed6df77ffffff9f1e1e77fffffffc000ffff97ffffffdbffffffb7fffffffffffffffffffff6b6fffffffffffffffffcfb7fdfff77ff80039f1e1e77ffffe3ef8cc
  | 5, 11 => 0x1c00073f8000033ede0007ddffffffe7c7fffdfffffffffff0738e40060c08401808c08311ffffffe01ffff9fffffffffffff0000c1c00000c7220000e67c1ffcf807fffe7fe03fc0ffc3fff01fff00000ffffff81fff8e7fcb9fdfffffffeffffffff
  | 5, 12 => 0xffffffffffffffff000007fe1fffffffffffffffe03fc00003ffffffffffffffffffffff87ffffffffffffffffffffffff000fc07003fffe3ffc1ffc7ff801f80e7c7fffdffe03fc0ffc3ffffe000ccc80ffffffffb507ffffffffffffffb7dfefbfaf
  | 5, 13 => 0xe00387c03300d3c0e1b1a7e1e01f800707fff97fe33ff2fff3fffffffff0f3bffffffffffffffe03ffffff81ff80ff03ff0fffffffff332dbfffffffffffffc720736665b7ffff6b6dabffc001cf800000ffff8001c667ffffc001fff8000000000000
  | 5, 14 => 0xffffffffffffffff1bffb7ffffffffffffffffe71b8000e333ffffe000fffc0fffffffe000700003ff1e1e77fc7ee3effcf1cff9039b332dbff1bffb6d5fffc72000000007ffff6b60003fc001fff00000003f80000078e71c80000000000000000000
  | 5, 15 => 0xe000383332c83619b596d59fe000000000007ffff8fb0003ffffe0e0c0c32ffffffff8467ffffffffffffffc7efffffcffc0007f9800003f6fa0007f5ffffff0737fffb7fffffffffffffffe00000000ce3771f60007ffffffcdff97dfffffffffaf
  | 6, 0 => 0xfffff8003fc003ffffffffe01fe000073000007fffc000dabc738e40e6fcfb6cf86fdedf77fffffc001e1e01ffffffff8c0fffffffffffffffffffffed5ffffff0007ffe07fe03fc0ffc3ffffffffffffffffff1f7ffff001f3e0000078007000f000f
  | 6, 1 => 0xffffe7fffffff3ffffffe7ffe01f80e7c7ffe07ffbbfc0fff073fe40e6ffff6ffc07f81ff87fffffffffffffffeeffefffcffffffffffff03ffffffffffe01f80e7c7fffde71bb8fbe333fc001ffff0038fffff071ffffffe03ffffff81ffff0003fff
  | 6, 2 => 0xfffc00003fff03fffffe07fe039ff20007ffe07fe37ff6ffc0738e5cf8f0f3bcfb7fdffc66707ff3e01ffff9e070fcf3f0ffffffffffffffc3601b406d41fffffffffffff860330b2c233fc00000000000000000000007fffffffffffff9c00e3038c0
  | 6, 3 => 0xfffffffe3ffcfffffffffff9ffe000f80000007fffc000fc3fffffffffffffffff87ff9ffffffffffffffffffffffffffffffe397ffff3efffffff7ffffffe000ffff87807ffff8c0ffffffffffffffffffffffe79ffff07ff0001fff81fff0fff3ff0
  | 6, 4 => 0xffffff003c00e3ffffffff01839c72e7f7e7dfe71bb8fbe333f3ffdfe6ffffefffefffdfffffffff9f1e1e760000000000000fc073e3c3cefffddffdf199ffffffffffffff8003f00fc0000001cf80003b003700760067fffff9f000001ffffffff8cc
  | 6, 5 => 0x1fffffffffffffffffffffe333fffffffffffffffffff81fff807e000001e18063801c00730ffffffffffc0f3ffffffffffe39c720006664006c376b6da83f38e5fe6cccb6fdbeed6dfd7f00003e000000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff9207ffd55752ad940005bf5d0040f912a80a7a5d5214fc3cf38e45e6cccb65d9eed6db57c97ea149bfff81ff80ff03ff0ffdbe7ffffd7f3fffff9e7ffe8a49784850515e71bb8fb4010a008052244014549aa429b07ffffffffffffff56cab7aedfa
  | 0, 1 => 0xed6ffc242aa8affafffffa40bff240fffaaaea7fffd214fffca10e0522cc034549aec69b07f425f3e45fe079e975fcf3f0f3c820179911251767a90a6d5ffffff84855515ffffffff48175ff7faddfffebfff77ff7ffa7425f200154051e975fcf1205
  | 0, 2 => 0xfffffffffffffead956f5dbf4000007b7aaaea2a4d5214fffffe481fff555d4ffffa429fffdd4901edeaaba9ffb54853fffc56dffbe3ffceffaddffdff9925b28526ffae07fe03f00ffc11492fcf8f0f3bce3771f7c666bfeff5bbfffd7ffeeffefff4
  | 0, 3 => 0x3ce30179b33251767bb4a6d5e8a497e7c7879de71bb8fbe330a098094af0f04ce08f189c61c97ea149bfff815680b702df092fd42937fff03ff01fe07fe1fffff84855515d5b2adeb0003fe48109000000ffffa428902c97ea149bfff81ff80ff03ff0
  | 0, 4 => 0x804942803fc003d201f807e00000007b7aaaea00000000b7eafa480fef555d4ffdea429fffdd6da060e1e18863911c10733fffffc242aa8affffffffa40a00000000000002a4d521448164a400a4d555c0ffc02401ff87425a3e45fe029e975fc53f0f
  | 0, 5 => 0xe84be7c8bfc0f3d2ebf9e7e1e8a49784850515e71bb8fb4013ea481f6f555d4fffaa429fffa2925f9f1e1e77144aa3ae8c8fffffc242aa8affffffffa40b25fa8526fffe07fe03fc0ffc3a12f9f22ff03ca0205a5168536815eb640007e007f00fc00f
  | 0, 6 => 0x92fd4148aaa853ff01fe024148a497ffffafffc512a8ebb7ea4b650a4dff5c0ffc07e01ff87ffffe12155457fffffffd205a84bc3c8bfc0d3d26bf9a7e1e79c722f36665b2ecf76b6dabca12f8522ee03c549afe79b07c97ca149bffb81ff80fe03ff0
  | 0, 7 => 0xffdbe7ffffd7f2ad956945bf525b28526ffae055a02d00b7c100029c20f0038c4327071c065425e1e45fe069e935fcd3f0ffffffc242aa8affffffffa40a8a49784850515c512a8eb000000000f6f555d4000000016fd7fedf212154051fffffcf1205
  | 0, 8 => 0x284bc148b380d1526bb9a6c1e5097c2917701e2a4d7f3cd83d1492fcf8f0f3bce3771f7c661e71c810111044bb3ddad9205fffffd7dbbbafead956f5c955af78fd6e99fe5d5b289cb27c3fe481fff555d4ffffa429fffa2925f9f1e1e779c6ee3ef8cc
  | 0, 9 => 0xff9207ffd55753fffe90a7ffea3c2582a66644aed0b689da83b5bffffafff3faa255bd76e515abc4a77986eaadb7d9d765fffdbe7ffffd7f3fffff9e7ffffffff84855515ffffffff48145ff7e0ddaafeb0b455bd6078618e374326669344c22524950
  | 0, 10 => 0x17b41837403f0c2d1406181e000dbf0005551580002deb00005ed06fff55fd70b4501876fd20b6fe021554560042b7ac000a84b43c8bfc053d26bf8a7e1f509687917f80a7a4d7f14fc3c5ed06fb255a170b4501876857fc903ffeaaba956ca0002dfa
  | 0, 11 => 0x92d942937fd703ff01f807fe18adbfe7c7d79dff5bbffbeb32fbff4fefffff6ab445bc56fd5d7fa1edffffa9ffb5ff53fff92d942937fd703ff01f807fe175b687b7afaea18e44704bfeefa480fef555d4ffdea429ffff425f209b54bd1e975fcf12f5
  | 0, 12 => 0xd7fdffbf7fffefffddffdfff879c72544cccb12ecf76b66d54e38e0566cccb45d9aed69b57800001edeaaba8a9354853fff85495aa43fc00fd215f81fe00da4d7ad90051f801fc0ff003ca12f0522ee034549afe69b07ebfeffdfbffff7ffeeffefffc
  | 0, 13 => 0x6dfbdbfffffc00016f5dbf5dadfffd97fd1fff5ffffffc3ffedafffff5ffffffff5fffff9425f0a45dc078a935fcf360fe84be548bb80f3d2ebf9e6c1e8a497a787071de71bb8fbc232ea480f6f555d4ffdaa429fffc97ea149bfff81ff80ff03ff0
  | 0, 14 => 0x3c820179911251767a90a6d5e8a928e7c2d288671b9510e33315b7fa90ffa2bfeb77ff7f8262b6fe12155457fd6effed204e84be7c8bfc0f3d2ebf9e7e1faf683d6e88fe1d5b280c327c3b5bffffafff3ffebffffffe7f425f3e45fe079e975fcf3f0f
  | 0, 15 => 0x56df8242aa8ac00156f5800125fa8526fffe07fe03fc0ffc3fe481fff555d4ffffa429fff9437fca45dd47ea935ffff60f0049e0002a80a0000169400008a497e7c7879de71bb8fbe33043840044ccc805d806d01b50497ea149bfff815680b702df0
  | 1, 0 => 0x92fd42937fff03ff01fe07fe186e32d0ccccb15130a4a22543b5bff090aaa2bfebffffe9029e71c8bcd9996c1208928a4aa28430148b30051526bb0a6c1fd04c3f912ad0bfa5d52d7fc3ffe48109000000ffffa4289029e71c8bcd9996c1208928a4aa
  | 1, 1 => 0xfffffc242aa8affffffffa40aa5214e12f807c62b93838e0f2ebfd0f6ffffd4ffdaffa9fff9e71c8b459906cbb3ddadb60fe84be7083e80e3d2ebf9e741a8a497e7c7879dc512a8eba32315b7fef8fff3baa255bd76e4618e36aecccd3b44c225264aa
  | 1, 2 => 0x17b4b837403fac2d1407581e125fa8526fffe055ad6dd4b7d55ed0f0dd00fcb0b6501960781e61c0bcd98968bb3dd8d36af006df8002aa8ad526bfffa40a2f68306e807e1afefd2d74bd752a1dac433c8aa92413144d022925f9f1e1e77355babbeac9
  | 1, 3 => 0xd7b4beb77d7fafffddd7dffe90c71a370e1e39362b31b2c67001b7e000aaa2b00005bd60000036fdedfffffe0000b7aedfa2c639168b320d9727bb5b6c1e58c722f16661b2e4f76b6da3c0000000000000549aa428902ffc903ffeaaba9ffff4853fff
  | 1, 4 => 0x4524bd2c3828ef38ddc7de0198adbff7c7ff9dff52bfebff2315b7fef8fff3bee377bf7ee67ffffff65ff47f56cab7aed0abaffc3dbffffd3ff6bffa7ffe8a497e587851de71bb8fbe0311492f397a5aefce3771f6a9b7425f3e45fe079e975fcf3f0f
  | 1, 5 => 0xc31c6e864ccd27dbeedaeb6aa2fb3c06ed52f405a2ad2803c0f38e45e6cccb65d9eed6db57fffffe1215545756cab7ac000e84be7c8bfc0f3d2ebf9e7e1ffffffffffffffd5b2adebb7eba12f9f22ff03ca0205a516851c4100acc88928bb3548536af
  | 1, 6 => 0xfcebf4202aa0abf6fbfdf240b00da85247ff807f403fc0ff0001b7e000aaa2b549afffe902fef7fe12155457ff7ffffd205ed6fff3e3ebceffaffffff59a252007b7aaaea00a00000b7e8f38e45e6cccb65d9eed6db57c9485d49aaabd7ff8048afff0
  | 1, 7 => 0x92fd42937fff03ff01fe07fe1ffffffffffffffffffffffffcf38e45e6cccb65d9eed6db57fffffffffffffffffffffffff92fdc39b7fffc3ff49ff87ff98638dd0c999a4d13089492540f239a5e66669d5d9eb6bbb579d490020e0018802910010033
  | 1, 8 => 0xffffffffffffffff95ff5fff5fffffe7c7d79dffffffffeb351492fcf8f0f3bce3771f7c66497ea000155401ff80ff01200fffffeb77fffaffffffffffebaffbf84855515fffbbffb4813fe481fff555d4ffffa429fff9e6180bcd98928bb3dd8536af
  | 1, 9 => 0x3ce39179b332d9767bb5b6d5e2f68306e807e185a280c303c0ffde65ffccff75fdfedefb7fdd6da060e1e1884280140053292fd42937fff03bd01ee07be07f2402ffa22ea2fefd214dbfc5ed060dd00fc30b4501860785f7fa1fdffffa9ffbdff53fff
  | 1, 10 => 0xfaffe7dbfffff3ffebffe7ffffffffffffffffffffffffffff1cf3fef9f3f7bee7773f7cee2082170306061304422124840badb40c1c3c310c7223820e6679dff2f37775faecf7fffdabc5ed060dd00fc30b4501860787fedf3ffffebf9fffffcf3fff
  | 1, 11 => 0xffffffffffffffffffffffffe79c722f7e66fb2ecf76b6dbfdb40af5b20003f002500560057ffffff65ff47ffffffffff0fc37dfe866eedae89856f592a175b680000500018e447040804a18e4522cc836549aed6db07fffffe12155457fffffffd205
  | 1, 12 => 0x4524bf3e3c3cef7affd7ff59b75b681838786218e447041ccffe481fff555d4ffffa429ffff425f3e45fe079e975fcf3f0f7de7bf7fbf3eff7efff7ffdde0841227060619260b30b2c233fffff5f6eeebfffffffffb57a2925ffffebfff9c6ee3efdfe
  | 1, 13 => 0xc21c66824ccd2289804a412a08a497ffffafffe71bb8fbf7f91492fcf8f0f3bce3771f7c667d4903edeaaba9fff54853fffffffffffffffffffffffffffe79c722f36665b2ecf76b6dabd1492fcf8f0f3bdebff5ffd669e71c9fdfbbbecbb3ddadbfff
  | 1, 14 => 0x24180000280c000006180008a497eff7a7dfe71bb8fbf3b9b49afdfaf4f3fdebff5fff678bda0c1ba01f86bfbf4b5d2f5c3100686444502898400012a125fa8526fffe07fe93fd0ffd3b52f9ffaff53cfebffe79fe7df7fe9fdffffedffbdffdbfff
  | 1, 15 => 0x92fd42937fff03ff6bfea7fea79c722f36665b2ecf76b6dabfa12f9f22ff03cf4bafe79f87ffffffffffffff56cab7aedfae84be7c8bfc0f390c9e9c7a1c79c722d16641b2ecf76b6d83fff4e1fffdd5f4ffffec69fffebfeff5bbfffd756cab7aedf0
  | 2, 0 => 0x3cefd179bbbad9767bffb6d5eda057ad90001faa5fd23f483eeb6d03070f0c475daae28b9be024f3c41fe071e964fce3f0c6d02bd6c8000fc00fe01f801e25680026807e005a000c003c2fbfd0feffffd4ffdeffa9fff88400008888900bb0048036a0
  | 2, 1 => 0xfffffc242aa8affffffffa40bfffff84855515ffffffff4817ffffffb2ffa3ffffffffff87c024a000154001e900fc01200ffffffffffffffffffffffffe8adbfe7c7d79de71bbdfbe3300092e000a0a2b000051d60000bda0c1ba01f86168a030c0f0
  | 2, 2 => 0x804942803fc00280016805a00af697e7ef87fde7bbb8fbe3f0149060d800f030a0501860607ff9cbfffbbbedffffdadbfffe84be7c8bfc0f3d2ebf9e7e1ffffe8ffffffea7fffffd4ffffffffffffffffffffffffffffc97ead49bfff87ff80ff0fff0
  | 2, 3 => 0x92fd42937fff03bd01ee07be1f5b7cfb7ffafe7ffd7f3cfffc00900848f0f00ce007181c6036b3dfbf5f9e7fbd7ffbffecf000081083000c110498186019fffffffffffffd5b2adebb7ebfffff090aaa2bfffffffe902a2925f1b1e1e579c6ee3ef8c4
  | 2, 4 => 0x4524bc36283caf38ddc7da1888a497a787071de71bb8fbc233fffff5f6eeebfffffffffb57a2925f9f1e1e779c4ae3af8c87da6bf7fbd3eff7effd7ffdde0800027020208260b1010c2324bf50a4dfffc0ab405b816f81e5148bcd8996cbb3dcadb6af
  | 2, 5 => 0xe84be7c8bfc0f3d2ebf9e7e1fffb7cfffffafe7fffff3cffffa1bfff22ffa3ff4bafffff87fef7ffffdfff7fff7ffffffefbeffd3fbffffdbff7bffb7ffe8a497ffffafffc512a8ebb7ebfffffffffffffffffffffffffffffe12155457fffffffd205
  | 2, 6 => 0x1526a90a240a000007b52aa8a00000000b72aebff0f6fffff4ffdaffe9fff818a040320068204820104050faffe4002aa8a3ffebffe240a71c702b36665a2ecd76b4dabcffce45ffccdf65fdfed6db7fa2925f1b1e1e579c6ee3ef8c4
  | 2, 7 => 0xc00866800cc02280804841201d29fdf9d7f99efb5dff7dfd3fa12f9d22fe03cf4bafe79f07abda1e1ba01f9616ca032c0f028438148b300d1526bb1a6c1f25e20526eeee07fe03680ffc30c50ba1931349a26110924a87425f3e45fe079e975fcf3f0f
  | 2, 8 => 0xff9e6fffdddf77fffedaefffe2f68306e807e185a280c303c0f38e45e6cccb65d9eed6db5780000000000000a93548512053ca29179b132d9767b95b6d5fff240fffaaaea7fffd214fffd1492fef9f1f7bce3771f7cee7ffffe1bb55fd7fffffffd2f5
  | 2, 9 => 0x3ce39168b320d9767bb5b6c1ff997cff37fa5e7edf7f3cfebe086102010304020400200088618e374206641344c225249003cc38179b312d1767bb1a6d5fffffffffffffffffffffffffd1492fcf8f0f3b8a2551d74645d6da1edebeba842801402dfa
  | 2, 10 => 0x2c639178b330d9727bb5b6d1e8a497e7c7879def5ffaffeb375ff7faddfffebef777bf7efa00000000000000003500500054524bc242828af7affd7fa40b75b681838786218e447041cce4bf7ea4dfffebffc07fd7ff822925f9f1e1e77bd7febffacd
  | 2, 11 => 0xfaff47dbffff53ffebfea7ffe252000028006000a0000000c00031a00022209000012920001421c0a4598068a935d8d360fe84bc7c8bfc0d3d2ebf9a7e1e8a497e7c7879de71bb8fbe333f3afdfe6ffcbefdbeff7dfd7fff9cbfffbbbedffffdadbfff
  | 2, 12 => 0x28438148b300d00001210481400dba0005551100002de20000e38c0566ccc945d9aed29b579425a0204140080011141000392fd42937fff03ff6bfea7fea508702916601a2a4d7634d83fff6f9fffff5fcfffffe79fff9e71c0bcd99968bb3ddad36af
  | 2, 13 => 0x6d02a56c8000f000fe01e001e588702f16621a2e4f7634da3f5ed2fefdf5ffbffe575d7ffc000001edeaaba800000002dfa4524bf3e3c3cef38ddc7df1988200580800004801080090000e30e0566cc4b45d9aec69b57a2925f9f1e1e77bd7febffacd
  | 2, 14 => 0xc31c6e864ccd2689844a492a1ffe72fffeeefb7ffff6b6ffffffffffffffffffffffffffffffc903ffeaaba9ffff4853fff000003dbd5575000000005bf47f6c32ffa27ebafefd2d7dbfe4bf50a4dfffc0ffc07f81ff80bda0c1ba01f86168a030c0f0
  | 2, 15 => 0xd7fdffbf7fffeead956f5dbf18093cd005d81450102d282400f28845e644c965d9ea52db57ffc903ffeaaba9ffff4853fff000003dbd5575000000005bf479c722f36665b2ecf76b6dabd1492f090a0a2bdebff5fe902ffffffffffffff56cab7aedfa
  | 3, 0 => 0xfffffc242aa8affffffffa40a00dbf0005551580002deb00011492fdfaf0f3fce3771f7c6700208000198000a900d8036000000000000000000000000001fffffffffffffd5b2adebb7ebfe481fff555d4ffffa429fffffc903ffeaaba9ffff4853fff
  | 3, 1 => 0xd7b4bfbf7d7fefffddd7dfff925fa8526fffe07fe03fc0ffc3fe481fff555d4ffffa429fff9e5100bcd89928bb3dca536af4500073e14144338dc80871980092800005000000005000003a12f9522ee03cf4bafe79b07ffc903ffeaaba9ffff4853fff
  | 3, 2 => 0xc35d6e864ecd2689846a492a125fa8526fffe07fed7fd4ffd4f38e45e6cccb65d9eed6db57ebc8035ba22b8156ca00009f0ff9207ffd55753fffe90a7fffd0dfcfb57ff9e7f5d7ffcff3ffeca5fffd5df6ffffe56dfff9421c0acd98968a935d8d36af
  | 3, 3 => 0x6df8002aa8ac00016f58000500502916201a2a4d7234d83ffe481fff555d4ffffa429fff9ffbccbff99feebfbfdbdf6ffffffffffffffffffffffffffe79cf32f36675baecf76f7dabd1492f090a0a2bce3771f68027fc903ffeaaba9ffff4853fff
  | 3, 4 => 0xff922fffd55777fffe90efffe0000000000000084442040804a00805220001400088008005fffffe12155457fffffffd205fffffea66eedaffffffffb6ab8638d80811104d1308949000000000f6f555d4000000016fd22925ffffebfffbd7febfffff
  | 3, 5 => 0x6d40002aa80000016e00001fff7efffffeff7fffffbefffcf38e45a2cc8365d9eed6db07e9feb74bbfff9356c2b726df0eb5be7ceffc5f3dbeff9e7ebe79c722f36665b2ecf76b6dabfa12f9f22ff03cf4bafe79f879e5148bcd8996cbb3dcadb6af
  | 3, 6 => 0xfffffc256aabaffffffffa46a580402f12220a2e4f5214da3fa12f9f22ff03cf4bafe79f879e71c8bcd9996cbb3ddadb6af92fd42937fff03ff6bfea7febffb68fffffaea7fffff14ffffa12d1f22ff014f4bafe29f87e18e374326669344c22524950
  | 3, 7 => 0x4524bc242828af38ddc7da0087fef32fb6675bafeff6f7dabffedafffff5ffffffff5fffffe9feb74bbfff93ffc2ff27ff0821c42824ccd0289004a012a1d097cf917f81e7a5d7f3cfc3ffffff5f6eeebfffffffffb57fffffeb65dd47fffffffff60f
  | 3, 8 => 0x92fdfa937fffafff01ff5ffe1f9d7eff37fe5f54922daab6a85ad040cd00fc20b4401840781e71c8bcd9996cbb3ddadb6afe84be7c8bfc0f3d2ebf9e7e1faf200f7eaaae87ffb9210fff3fe481fff555d4ffffa429fffe000034002200140400000900
  | 3, 9 => 0x3cc38179b312d1767bb1a6d5f25fa8526fffe055a02dc0b7c3a12f9f22ff03cf4bafe79f87fffffffffffffffffffffffffff9207ffd55753fffe90a7ffe82dbf808555158010adeb00011492fcf8f0f3bce3ff1ffc66ffffffffffffffdeeef7efdfe
  | 3, 10 => 0xed6ffffebffcffb8ddefdfb9dd0968f917f80a7a5d7f14fc3cf38ee5e6cccbf5d9eed7fb578bda001ba01f80168a03000f0ffffffecbfe8ffffffffffe1e79c722f36665b2ecf76b6dabc00000000000000000000000022925f9f1e1e77144aa3ae8c8
  | 3, 11 => 0xa84bc148bb80d3d26bf9a6c1f75b681838786218e447041cce43a50a44ffc80fd807f01fd07425f3401fe051e975fcf3f05fffffc242aa8affffffffa40a50870000440102a4d76344817fffd1ffffffd4ab655b816fd618e374326669344c22524950
  | 3, 12 => 0xffff44242aa803fffffea240b25fa8526fffe07fed7fd4ffd4f38c05e6ccc945d9eed29b57e18e374ba66f9344c225249f0badb40c1c3c310c7003800e6400dbc0005551400002de800035ff7faddbbfebab655bd64f80036fc001554560000b7ac000
  | 3, 13 => 0x28438148b300d1526bb1a6c1e8a497ffd7af9fe71bb8fbf73b5ed2f090a0a2bfff775f69027425f3e45fe079e975fcf3f0f92fd42937fff03ff23fe27fe3d097cfb7ffafe7a5d7f3cfffcf20a05e6c44b45d9ee469b57fe75fbfcdff97dfb7dfefbfaf
  | 3, 14 => 0x3dbd5575000000005bf4000007912a80a00000000b42bfffffffffffffab655bd76fd5425a06041e00861111c107033ce39179b332d9767bb5b6d5ffffffffffffffd5b2adebb7e8528040c400c820904010405000000000000000a9354851205
  | 3, 15 => 0xff9207ffd55753fffe90a7ffe50c702b16661a2e4d76b4da3fa12f9522ee03cf4bafe79b079ef1ccbed9996ebb3fdadf6af3cc38179b312d1767bb1a6d5fd097ff917f81ffa5d7f3ffc3d1492fcf8f0f3bce3771f7c667ffffffffffffffffffffffff
  | 4, 0 => 0x13401700000000001e0790402f32224a2ecf5214dabf0c71ba1933349a26112924a87425f3e45fe079e975fcf3f0fff9207ffd55753fffe90a7ffe8a49784850515e71bb8fb4010f38e45e6cccb65d9eed6db579e71c8bcd9996cbb3ddadb6af
  | 4, 1 => 0xfffffd7dbbbafffffffffed5fd097cf917f81e7a5d7f3cfc3c01b7e000aaa2b00005bd60007fc903ffeaaba9ffff4853fffe84be4002a80a2808169400002f68306e807e185a280c303c3a12f9f22ff03cf4bafe79f87ffc903ffeaaba9ffff4853fff
  | 4, 2 => 0xfffffffffffffead956f5dbf5fffffffffffffd5b2adebb7e85ed060dd00fc30b4501860781e71c8bcd9996cbb3ddadb6affe9207fbd55753fffa90a7ffff9d7eff37fe5f7edf7fbefebffed87fff55fd7ffffa5affffa2925e121414579c6ee3ed004
  | 4, 3 => 0xfaffe7dbfffff2ad816f45bf525fa8526fffe055a02dc0b7c0f3bfe5e6eeebf5d9effffb578bda0c1ba01f86168a030c0f03ce393fbf777d9767bb5b7ffe000002b32224a0000000092aaeb6d02050f0c031c88e08398961148bc58986cb93dcadb68f
  | 4, 4 => 0x3de7997fb33edd7e7fb7beddeda4d7ad95051fe71ff8ff403c00000f6f555d4000000016fd1e71c8bcd9996cbb3ddadb6afc31cfe864ccdae89844b592a18678fd0c99da5d13089cb2540a008010200004000880080019e71c8bcd9996cbb3ddadb6af
  | 4, 5 => 0xe84be7dbffd7f3d2ebf9e7ffe790402d12200a2ecf5214d83c5ed060d400e830b4501860500bc8001ba00b80168a00000f03cebf179bbb2f9767bfdf6d5fffe72fffeeefb7ffff6b6fffffffff090aaa2bfffffffe902aad25f9f9e9f77bf6eebefeec
  | 4, 6 => 0xed6ffffebffcfffafffffff9fff243fffaaaebffffd217fffefbce4fefdddf6ffdeed6dffffc75f3ecdff979fb75fef3fafbeffd0202aa88bff7bffb240bfffff84855515ffffffff48151492fcfdf0ffbce3771f7c7e7ff983fffbbba9ffffda53fff
  | 4, 7 => 0xc31c6e864ccd2689844a492a08a497e7c7879def5bbafbeb30fbde45efccff65fdeededb7f80005c00000056000000ac000fffffffffffffead956f5dbf4000007b7aaaea00000000b7e801b7e000aaa2b00005bd60001e77fcbcdddd7ebb3dffff6af
  | 4, 8 => 0x6190002220880001251000000000504888a0000000002543fffff090aaa2bfffffffe902a2925f9f1e1e779c6ee3ef8cc3ce7b979bb3afd767bf7fed5f8638dd0c999a4d13089492542eb6d00000a00075daae28902ffc903ffeaaba9deee4043dfe
  | 4, 9 => 0xc31c6fdfdddf7689844a4dbf5ffb7cfd97f81e7fffff3cfc3ffffff090aaa2bfffffffe90280000000000000a90048012004524bffffd7fff38ddc7dfbfd25fa8526fffe07fe03fc0ffc11492fcf8f0f3b8a2551d746422925f9f1e1e779c6ee3ef8cc
  | 4, 10 => 0x3ce39179b332d9767bb5b6d5fd097cf917f81e7a5d7f3cfc3fffffffb2ffa3ffffffffff87c97ea149bfff81ff80ff03ff03ce39179b332d9767bb5b6d5fff6d7ffffafffd5b2a8ebb7ebfffff090aaa2bfffffffe902fffffe12155457fffffffd205
  | 4, 11 => 0x3c820020000001767a90a240a790402f32224a2ecf5214dabc00000c6850510000000014647ffffe12155457fffffffd2053ce39179b332d9767bb5b6d5ffffff84855515ffffffff4817a12f9f22ff03cf4bafe79f8782800c12000006000a000c000
  | 4, 12 => 0xeb5fefceffcdf7dbeffbefebfaf697f7efaffdd5b2a8ebb7e25ff56addfffc3ffc57f87ff87425f3e45fe079e975fcf3f0f92fd42937fff03ff01fe07fe18638dd0c999a4d13089492540f38c05e6ccc945d9eed29b578bda0c12001406168a030c000
  | 4, 13 => 0xfffffffffffffead956f5dbf5fffffffffffffd5b2adebb7e9b40af5b20003f003f807e007a2925f9f1e1e779c6ee3ef8cce84be548bb80f3d2ebf9e6c1fffffffffffffffffffffffffffffff090aaa2bfffffffe902f425f3e45fe079e975fcf3f0f
  | 4, 14 => 0x6d02bd6c8000fc00fe01f801e0000000000000000000000000ffffe5ffeefff5fdfffffb7ffe75fabcddd97dfb7dfefb6af3cc38168b300d1767bb1a6c1eda057ad90001f801b803b003aeb6d01060e08431c88e08311c97ea149bfff815680b702df0
  | 4, 15 => 0xe84be7c8bfc0f3d281f947e15d097cf917f81e7a5d7f3cfc3cf38e45e6cccb65d9eed6db57e18c334326629144c22420950e84be7c8bfc0f3d2ebf9e7e1f8218dd0c19984d11089492502eb6d03070f0c431c88e083999e71c8bcd9996cbb3ddadb6af
  | 5, 0 => 0x3ce39179b332d9767bb5b6d5e000002910000a00000000002bfe481add555c0ffffa429ffa9f79c8bcf999ecbbbddadb6bfc71c7ea64ccd2e89944a592a000000183828620000000014c8000000000000044122020802618e3743266693edf76d75b55
  | 5, 1 => 0x6df8002aa8ac00016f58000da057ad90001f801fc03f003ff3afdfa2ff83efdbeff7df87fff9cbfffbbbed56ca928adfa17b41ab7447f0c2d1406193e1ff240fffaaaea7ff29200ffe801b7e000aaa2b00005bd60000000000000000000000000000
  | 5, 2 => 0xe84be7caffc5f3d2ebf9e7ebe79c722f16661b2ecf76b6da3d0400b01000009002100120005d6da00001400042801400000e84be7c8bfc0f3d2ebf9e7e1ffffffffffffffd5b2adebb7ebfe481fff555d4ffffa429fff9e71c8bcd9996cbb3ddadb6af
  | 5, 3 => 0x4524bf3e3c3cee2895475d190790402f32224a0482000092a80000000000000549aa428902de75e9fcdff96dfb3dfedbfaf4524be262c2caf38ddc7db089d0dfff917fd1ffa5d7ffffc3fb1afdfe2ffc3efcbeff7dfc7bef3dfbfdf9f7f164ab3aecea
  | 5, 4 => 0xc31c46864ccd0289844a012a1d097cf917f81e7a5d7f3cfc3ffffffffffffffab655bd76fd5d6da06041e00863911c1070392fd43dbffff53ff01fe07ff400000526aaae000000000b7c0f20805e6444945d9ea429b57e9ce3743a6679346c22524970
  | 5, 5 => 0x8acb7e7c7e79def5bbefbfb33a12f9f22ff03cf4bafe79f87e18e374326669344c22524950e84be7c8bfc0f3d2ebf9e7e1fd297df997f81efa5dff3dfc3ce38e0522cc8345d9aed69b079e71c8bcd9996cbb3ddadb6af
  | 5, 6 => 0x6d02bd6c8000fc00fe01f801ffffffffffffffd5b2adebb7e8f38e45e6cccb65d9eed6db57c97ea149bfff81ff80ff03ff0fffffc242aa8affffffffa40a00000000000002a4d52144814f3af45e6cecb65d9eef6db57a2925fdfbebff79c6ee3efdfc
  | 5, 7 => 0x6d02bc240000ac00fe01f800bfffff84855515fff2bfeb4803fedafffff5ffffffff5fffffbef3dfbfdf9f7fbf7ffbffeef55e5bf3f3f3eef7eddf7dfdd879c722f36665b268b34b2d2b8b00a45a200036001e806c0079e71c8bcd9996cbb3ddadb6af
  | 5, 8 => 0xe8020400000003d2ea90a240bffffffffffffffffffffffffffffffdfefefbffffffffff77ffffffffffffffdeeef7efdfeffffffffffffffffffffffffefbcf7afb7675fefdffeffdabda10e9d22fc03cd4bafc79f07bef3de12151457bf7ffbfd205
  | 5, 9 => 0x7ce3b779bf32fb76fbf5f7d5fff6d7ffffaffff7bbb8fbf7fbb4081ffa55514febfa429fe7ffffffffffffffdeeef7efdfe3ce391383230c9767bb5b651bd0054f917a81e7a5d7a3cfc3ffffffaddfffebffffffffffaffffff9f1f5e77deeef7ef8cc
  | 5, 10 => 0xfaffe7c8bfe8f3ffebffe7e1e79c722f36665b2ec236a2daa9f78e5dfedcdb6dfbfed6df77ffffff9f1f5e77ffffffffacdffffd7ffffffdbffffffb7ffffffffffffffffffffffffffffffffffffffffffffffffffffffdb5f9f1e1e77ffffebffacd
  | 5, 11 => 0x7d82077f9516537efe90a7ddfffffff7effffdfffffffffff4e30c01060c08411888c08311fffffffffffffffffffffffffba9200c1c14310c7221020e67f5ffcfb7ffffe7ff03fe8ffebfffd1ffffffd4ffffffa9ffffffffffffffffffffffffffff
  | 5, 12 => 0xffffffffffffffff95ff5fff5ffffffffffffffff2bfebffebfffffffffffffffffffffffffffffffffffffffffffffffffd2fde79b7fffe3ffc9ffc7ff9affbff7effffdfff2bfebffe3fffff0d4eeeabffffffffb52fffffffffffffffffffffffff
  | 5, 13 => 0xe84387c8b740d3d2ebb1a7e1f2dfba776ffff97feb3ff2fff3ffffffffffffffffffffffffffffa3ffffffa9ffcaff03ffafffffffffffffffffffffffffffe72afb6665b7ffff6b6dabffe481cf850510ffffa429d66ffffff5bbfffd756cab7aedf0
  | 5, 14 => 0xfffffffffffffffffffffffffffffffffffffff7bbbdfbf7fbfffffaddfffebffffffffffaf6935fff5ebe7ffd7febfffcfbeffd179bbbadbff7bffb6d5fffe72848444117ffff6b64815b40815b200014003f80280079e71c81011104412089288000
  | 5, 15 => 0x14e191393332c97659b596d59ff6d784850515fffffaff4817fffff4f0eae3bffffffff946ffffffffffffffffffffffffffc8207f9955253f6fa90a7f5fffffffffffffffffffffffffffffff090aaa2bef777bf68027ffffffedffd7ffffffffffaf
  | 6, 0 => 0xfffffea43fe8afffffffffe0bff240afb2224a7fffd214dabcf39e4deefcfb6df9efdedf77ffffff1b1f5e57ffffffffac5ffffffffffffffffffffffffffffffd6effff5fff2bfebffc3ffffffffffffffffffffffffb40152a4400078007500f000f
  | 6, 1 => 0xffffe7fffffff3ffffffe7fffaffa8f7efffe87ffbbfd0fff2fbff4fefffff6ffc47fc5ffd7fffffffffffffffeeffefffefffffffffffffffffffffffffaffbff7effffdf7bbbdfbf7f3fe4a9ffff55fcfffff479fffffffa3ffffffa9ffffff53fff
  | 6, 2 => 0xffff46b77fff03fffffea7feb7dffa566ffff17fef7ff6ffd5f79efcf8f8f3bdfbffdffd66fd7ff3edfffff9fff5fff3fffffffffffffffffff95ff5fff5ffffffffffffff7bbbdfbf7fbfe48109000000ab6500000007fffffffffffffdecaf7afdfa
  | 6, 3 => 0xfffffffebffcfffffffffff9fff240fd92a80a7fffd214fc3fffffffffffffffffffffffffffffffffffffffffffffffffffff7bfffff7ffffffff7fffffff6c0ffffafea7ffffad4fffffffffffffffffffffffffffffd7ff349bfffd1fff5fff3ff5
  | 6, 4 => 0xffffff2c3ea8efffffffff41afbcf7eff7e7dfe79bbcfbf3bbfbffdfefffffefffefffdfffffffff9f1f5e7756cab7ae8c8d7fdff3e3ebcefffddffdf599ffffffffffffffff2bfebffe91402f4b00003b003700760067fffff9f1f5e77ffffffffacd
  | 6, 5 => 0x1fffffffffffffffffffffffffffffffffffffffffffffffffc96ca040a1e18063801c00730ffffffffffffffffffffffffe79c72062666512ecf76b6da97f38e5fe6ddcb6fdbeed6dfd7f40103e44aa02940400002d0a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 99 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 99 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 815 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 815 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 815 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 815 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 5
  | 6 => 32
  | 7 => 287
  | 8 => 177
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdfeef5589d00c77484178b731ddaca220989619e
  | 6, 0 => 0xfe4f46e3fa65c992f468ca1cf332014bf2d7cceaf07f4ccbeff0fee4eb10593ee8f15023d8f61c83d07f1189c41e6de6be4a0bf7b795d588afcd0562ab8f73dfa6ff2d2b99c75a9396513b759476ea1381ffd2f154c58acb4c68bc3242e1aedb1f0b23be1e2fcca41aad7e3819acabee1524a6f71063ffc60f36043f00c36fed
  | 7, 0 => 0x3e06d4c33d459d153c5a87423bdd40a6393e2975388dab2735d32f5834fd8f9434169700341521d832607e9c32574ada30fdb59830cc821c2e31d6302dc2dfc42d8fa4172d3c4e342cd3970b2cb24ee02ba14e5f2aafe87f28d8faf32898237227b71d742616ccf425b09a1424e08d722465667b23eb44e023d66c0123b2bb5a23aa15062086e9f01f88a60e1f4709081c9b82401bcad3701ae8699019f69888195f3bea1948a5cc188fb14f16d9da4615e7beba146ac20b13a9910b1297dbf8124f981e11ed677b112dad700c7697f70b802fe30b1def470ae507220ac65b250a7fa2dc05576b580508f76c039d8bc802f837d302dd72760285c8da01c0a2e7
  | 7, 1 => 0x6f61bd9c6f2616a76cf2dada6c3955c36b78404b6b56c2126a7398016770f19467019dd066dbb401663e0670662ec624640b0b2163ea43a363e67dd563e0daa3629bae8561c8440f60ed95f05e168d085d8b50955d81b6995ca815a85be9bf4c5b4549cd5b2597be5ab74c2b5aa9b1995a659f5158ee558456c60c835476faa3545d04a753877f1852b0354c51b27c0b51234980508cb8124fe661fa4fdc9dd44f794c924f29e0d14f10b6a24deb8f024d76db8b4d599d444c1affd44bf172314be2eb4c49e1d71549a100fa487a726247f53279471f02be45e1b81644b8afa14405252043c3903843c02be1438a343e438657244345d1d1411cef863fa462ac
  | 7, 2 => 0xaaa477dfaa2adcf2a9430d46a890d603a84c7657a7d3d57ba7a2f1cea6daaecca616e4bfa49e2640a46037bda257c8cfa00a0aa49dbfc3e49ce7d7389cbee8b199cf7a309865aac09845fb439751a6df973c8cc796d95f6594f64d1294c45f1a9306621791e4cba99066cae3901edd42901d9a778e112fb38c5bedf68c5abc3c8b313f378a09ebf9887a3a62876543ae8698f625857a9b8083b3d10982bdd06b816145a27f34ac6f7f16c98d7ddaa5077d96e0037d6d98b07c35fc257bc7bc8f7b87862a7b694c667a7d515179f6d08479a807f87966c62c78273e6276e2be9a758df98c74c31e33746f70fc744b2fc6740f871771b9222870dab2b3709007b3
  | 7, 3 => 0xe4ae07dde11b01c6e0277a65e0183b01dfdf8bdfdf752a01df1e4874dd85be9cdc2f9540dc0ef2b0db57c61adb234179da706628d8c49050d833a1aad739dc77d6cee20ad5f63ab4d53a5323d4e71ac7d4d7b492d31ebaeed23315a7d070411ccffc8818cdd53e1bcdb5eb8acd12eb77cc76e58bc9c41893c4a68e92c490a242c444f3fac3de79fcc3a682a9c24e5a2fc11c134cbd3559e1bc6a13d8ba389469b78e6097b787051bb777c4cfb6b87180b601938fb5c738d6b5c72fceb5a4d64fb44b4698b398956eb38e477eb34a013ab2d3af00b28eac9cb288bb04b044a1abae42d19aada54cd5ac20b071ac013418ac004ad6ab92c3c0ab8d39dcaad5f81f
  | 7, 4 => 0xffa6754effa0ef7eff17005dfeff169ffe2600bafc8ae343fba17b77f88b93dff72cb833f6bc8ae0f5aa601df55246cef53ae9b1f4f3ec6bf323f456f29d48ebf06e3af4f0231878eff34a12efd9d97defc8a02fef5b5754ee9f484bee587d50ee42a838eaf3ab7deab87239e74e6f55e5fdd998e59e1bbbe53031e4
  | 8, 0 => 0x5ab1743c5aa50f235985c23758d9d41757897d1857071c3855ca6f1f52d9dbb34d654bd94d625a1e4b68370a493fdda94732c7a146710d204518904743007ac4412705513ff68f7c3f2081f13ebff62d3d4653de3d421e443cecc7523c82caf53c1a0eb13958a0f3378e462f343d60ba31caa44b315793512f2a78582eaf12402e1d54c32b6edaf12a9d954d27fbd727264ef7d723c8f7f123ba19b02337f35b1f233dd11aea0a4d194af0fa1795e89715d5932112859ef01207000811f56dd81133706110fb98ac0fccaf800f3fa5900ebc67fb0dd52f760c0d30c8089092cb0833f08107b290a5074f616d0542e9eb04d9263802aad2c502364b0c00e490f2
  | 8, 1 => 0xbb57e24fbb3c7291bac7e909b91526ddb8d96746b87c35b6b359fd8cb2f317fab074c118ab8343f3aa179779a61d6b52a54897d8a390573ea02f27be9f1e214a9ea809f79d88b8ae9c2db8489a6fb1559a2e810c95f6170295cf9faa95beaa3695a5e4029575775e93ed392e92e93b1e8ed83cbc8dbb17a38d6ad0bf8b1feaf787d44ae6878bfb7785618e7783f51b858245fc6c81a96b4a8162dfe37e6dab6a7d7af2fe7c5cd0ed7a73dcc577e7dc9d775fe21d76ce8273769239d8758352767506df3b74c2d76b74b531aa73f5bfea738e4b246ce1db266be756ea696c7d4d661c891c65a9e554657e3cb1653f837661ea5a3f615fcb715dfdfb1f5df50354
  | 8, 2 => 0xff4ee851ff42f187fbb07c3ffad91c3efa8ae9a3fa15893bf9cf5244f98822def9305a69f6ba45b7f65a6128f60d202bf4062968f3481209f11ca230f0ec9208ed407379eb937f53e9b49d18e98d012ee90c618ae682d354e39c45fae1b418c1e02ff8c6dfdc66f4def13f23dd4e61d9d8a178c2d85ec19bd5785759d3803890d2cc32a8d12c9509cfa4eee7ce88a557cd087d4bcbf8a2e1cad798a1c7b2b977c28895cfc23db30dc13ca045c11ea7c2bf932072bda2c2a9bd803bb0bbec2fc5bb73ec4e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x600c82004c18040098300801b04010036080200
  | 6, 0 => 0x100200002004000060080000c810000100200003004000040080000c810000180200003204000064080000c8100001802000032040000640800008010000190200003204000040080000c8100001002000032040000640800008010000100201803208000040080000c010000180200003204000040080000c0100
  | 7, 0 => 0x800000000000000200000000000000000000000000102000000000000600800000000100000000000000000000000800000000000000000000004000000080000001000000000030040000000008000000100180200002004000000000800000010000000000000004000000080000000
  | 7, 1 => 0x2000000040000000800000000000000000000000000000000000000000000020000000400000008000000000000002000000040040080000000010000000000000004000000000000001000000020000000000000008000000100000002000000040000000800000010000000000000000000000080000001
  | 7, 2 => 0x2000000040000000000000010000000200000004000000000000000000000020000000400000008000000000100200000000040000000800000010000000200300400006008000000001000000000000000400000000000000100000000000000000000000800801000000000200000000000000080000001
  | 7, 3 => 0x40000000800000010000000000000004006008000000000000000020000000000000008000000100000000002004000060080000c0100000000020000000000000000000000000000002000000040000000000000010000000000200400000000080000000
  | 7, 4 => 0x800000000000000000000000000000000000001000000000000000400000008000000000000000000000040000000800000000000000000000004000000080000001000000000000000400000008000000100000000000000000000000000000010000000200000004006408000000000
  | 7, 5 => 0x2000000040000000800000000000000200000004000000000000001000000000000000400000008000000100000002000000000000000000801000000000200000000000000080000001000000020000000400000008000000000190200002004000000000800000010000000000000000000000080000001
  | 7, 6 => 0x40000000000000000000000200000004000000080000001000000000030040000000000000000000000002000000040000000800000000000000200000004000000000000001000000020000000400000008000000000000002000000040040080000000010000000000000004000000000000001
  | 7, 7 => 0x200000004000000000000001000000000000000000000008000000100000002000000000000000000000000000000000000000000000000000000000000000000000400000008000000000000000003004000064080000c010000000000000000000000000800000010000000200000004000000080000000
  | 7, 8 => 0x3004000000000800000010000000000000004006008000000001000000020000000400000008000000100000000000000040000000800000010000000200000000000000000080100000000000000000400000008000000000000000000000000000000000000010000000200000004000000080000000
  | 8, 0 => 0x800000000000000200000000000000080000001000000000000000000000000000000100000000000000000000000800000010000000200000000000000080000001000000020000000400000008000000100000002000000000000000800000000000000200000004000000080000000
  | 8, 1 => 0x800000000000000000000004000000080000000000000000000000000000008000000100000002000000040000000800000000000000200000000000000080000001000000020000000000000008000000000000000000000000000000800000010000000000000000000000080000000
  | 8, 2 => 0x40000000000000010000000000000000000000080000001000000020000000000000000000000100000000000000000000000800000000000000000000004000000080000001000000000000000000000008000000000000000000000000000000000000000000000200000000000000000000000
  | 8, 3 => 0x2000000000000000000000000000000200000004000000000000001000000020000000000000008000000000000000000000040000000000000010000000200000004000000080000000000000020000000000000008000000000000002000000000000000800000010000000200000004000000080000000
  | 8, 4 => 0x2000000000000000000000000000000200000000000000000000000000000000000000000000008000000000000002000000000000000800000010000000200000004000000000000001000000020000000400000008000000100000002000000000000000800000010000000000000004000000000000000
  | 8, 5 => 0x10000000000000004000000080000001000000000000000400000008000000000000000000000000000000800000010000000200000004000000080000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
private theorem z6_320 : ∀ i, 320 ≤ i → i < 324 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 320 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 324 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320)))))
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
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2067 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 2064 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2067 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496))))) (range_split (range_split (range_split (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560)) (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624))) (range_split (range_split (range_split z7_640 z7_656) (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752)))) (range_split (range_split (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816)) (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880))) (range_split (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944)) (range_split (range_split z7_960 z7_976) (range_split z7_992 (range_split z7_1008 z7_1024))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1040 z7_1056) (range_split z7_1072 z7_1088)) (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 z7_1152))) (range_split (range_split (range_split z7_1168 z7_1184) (range_split z7_1200 z7_1216)) (range_split (range_split z7_1232 z7_1248) (range_split z7_1264 z7_1280)))) (range_split (range_split (range_split (range_split z7_1296 z7_1312) (range_split z7_1328 z7_1344)) (range_split (range_split z7_1360 z7_1376) (range_split z7_1392 z7_1408))) (range_split (range_split (range_split z7_1424 z7_1440) (range_split z7_1456 z7_1472)) (range_split (range_split z7_1488 z7_1504) (range_split z7_1520 z7_1536))))) (range_split (range_split (range_split (range_split (range_split z7_1552 z7_1568) (range_split z7_1584 z7_1600)) (range_split (range_split z7_1616 z7_1632) (range_split z7_1648 z7_1664))) (range_split (range_split (range_split z7_1680 z7_1696) (range_split z7_1712 z7_1728)) (range_split (range_split z7_1744 z7_1760) (range_split z7_1776 z7_1792)))) (range_split (range_split (range_split (range_split z7_1808 z7_1824) (range_split z7_1840 z7_1856)) (range_split (range_split z7_1872 z7_1888) (range_split z7_1904 z7_1920))) (range_split (range_split (range_split z7_1936 z7_1952) (range_split z7_1968 z7_1984)) (range_split (range_split z7_2000 z7_2016) (range_split z7_2032 (range_split z7_2048 z7_2064))))))))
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
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1280 : ∀ i, 1280 ≤ i → i < 1281 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 1280 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1281 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 z8_256) (range_split z8_272 (range_split z8_288 z8_304))))) (range_split (range_split (range_split (range_split z8_320 z8_336) (range_split z8_352 (range_split z8_368 z8_384))) (range_split (range_split z8_400 z8_416) (range_split z8_432 (range_split z8_448 z8_464)))) (range_split (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544))) (range_split (range_split z8_560 z8_576) (range_split z8_592 (range_split z8_608 z8_624)))))) (range_split (range_split (range_split (range_split (range_split z8_640 z8_656) (range_split z8_672 (range_split z8_688 z8_704))) (range_split (range_split z8_720 z8_736) (range_split z8_752 (range_split z8_768 z8_784)))) (range_split (range_split (range_split z8_800 z8_816) (range_split z8_832 (range_split z8_848 z8_864))) (range_split (range_split z8_880 z8_896) (range_split z8_912 (range_split z8_928 z8_944))))) (range_split (range_split (range_split (range_split z8_960 z8_976) (range_split z8_992 (range_split z8_1008 z8_1024))) (range_split (range_split z8_1040 z8_1056) (range_split z8_1072 (range_split z8_1088 z8_1104)))) (range_split (range_split (range_split z8_1120 z8_1136) (range_split z8_1152 (range_split z8_1168 z8_1184))) (range_split (range_split z8_1200 (range_split z8_1216 z8_1232)) (range_split z8_1248 (range_split z8_1264 z8_1280)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 62 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 62 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340183648392645145688831285530588086272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [4, 13]⟩, ⟨.and, [2, 14]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100040__k11_aux

theorem PEqualNP.Outside.V_meta_100040__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340183648392645145688831285530588086272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340183648392645145688831285530588086272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100040__k11_aux.upper, PEqualNP.Outside.V_meta_100040__k11_aux.lower⟩
