import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95971__k11_aux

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

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x757377707777777075737770777777707573777077777770757377707777777
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x777577707775777077777770777777707775777077757770777777707777777
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x1757175757775777377737777777777717571757577757773777377777777777
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xf5f5f5f0fff5fff0f5fffff0fffffff0f5f5f5f0fff5fff0f5fffff0fffffff
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x757175707775777075737770777777707571757077757770757377707777777
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (28, 12), (15, 13), (29, 13), (15, 14), (30, 14), (46, 14), (19, 17), (19, 18), (28, 20), (23, 21), (29, 21), (53, 21), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (27, 26), (30, 26), (35, 33), (35, 34), (39, 37), (53, 37), (39, 38), (46, 38), (43, 41), (43, 42), (46, 42), (46, 44), (60, 44), (47, 45), (61, 45), (51, 49), (53, 49), (51, 50), (53, 52), (60, 52), (55, 54), (62, 54), (60, 56), (59, 57), (61, 57), (59, 58), (62, 58)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 28, 15, 29, 15, 30, 46, 19, 19, 28, 23, 29, 53, 23, 30, 28, 27, 29, 27, 30, 35, 35, 39, 53, 39, 46, 43, 43, 46, 46, 60, 47, 61, 51, 53, 51, 53, 60, 55, 62, 60, 59, 61, 59, 62]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 12, 13, 13, 14, 14, 14, 17, 18, 20, 21, 21, 21, 22, 22, 24, 25, 25, 26, 26, 33, 34, 37, 37, 38, 38, 41, 42, 42, 44, 44, 45, 45, 49, 49, 50, 52, 52, 54, 54, 56, 57, 57, 58, 58]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [51879698563329]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 2
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdebae01f62a022c9
  | 6, 0 => 0xee12c54dd43a869fb03b1c5fa5d0888e69904ec93e51fe3b0b486ca2
  | 7, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0ffff0000ffff0000f0f0f0f000000000ffffffff00000000f0f00000f0f00000f000f000f000f000ccccccccccccccccaaaaaaaaaaaaaaaa
  | 0, 1 => 0xffffffff0f0f0f0f0f0f0f0f0000ffff0000ffffff00ff00ff00ff005555555555555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x652105432105
  | 6, 0, 0 => 0x69710c646910b649710a66975106469710646971864672106
  | 7, 0, 0 => 0x4697106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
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
  | 0, 0 => 0xafaf9e57f3f33ffe811fff540afaf9e0082003fffffe020800afaa0457f1502b43e41594fc0d655fbeb2fafdcbf1bee7b3bf
  | 0, 1 => 0x1fdf7ff505061a80c0cc0017ee000abffd0ff07e53fc2340e41184c40
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x78f1e03f3f33ffc001fff000078f1e0000003fffffe00000007800003f0000003c00000fc0c640d9630b8a8c0f09a639195
  | 0, 1 => 0x1fffffff870e1fc0c0cc003ffe000ffff80fe07c03fc33f0f659c6e6a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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

namespace S_95
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (28, 12), (15, 13), (29, 13), (77, 13), (15, 14), (30, 14), (19, 17), (19, 18), (28, 20), (23, 21), (29, 21), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (27, 26), (30, 26), (67, 65), (67, 66), (71, 69), (77, 69), (71, 70), (75, 73), (77, 73), (75, 74), (77, 76), (92, 76), (79, 78), (94, 78), (83, 81), (83, 82), (92, 84), (87, 85), (93, 85), (87, 86), (94, 86), (92, 88), (91, 89), (93, 89), (91, 90), (94, 90)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 28, 15, 29, 77, 15, 30, 19, 19, 28, 23, 29, 23, 30, 28, 27, 29, 27, 30, 67, 67, 71, 77, 71, 75, 77, 75, 77, 92, 79, 94, 83, 83, 92, 87, 93, 87, 94, 92, 91, 93, 91, 94]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 12, 13, 13, 13, 14, 14, 17, 18, 20, 21, 21, 22, 22, 24, 25, 25, 26, 26, 65, 66, 69, 69, 70, 73, 73, 74, 76, 76, 78, 78, 81, 82, 84, 85, 85, 86, 86, 88, 89, 89, 90, 90]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [87202046476545]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfa8f152e
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0ffff000000000000ffff0000f000f00000000000f000f000cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x26a886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfd4fe8fd4ff0afcf5cafcfccfffa00fff940ad4f48ad4fc0d6bcb7d6bcbf73b5ff73b7bfffffff000200
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80fe0f80ff007cf1c07cfccfff000fff000000f00000fc0c62c92c62c2a31906d319395ffffff000000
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 7 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 7 := S_95.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (15, 13), (77, 13), (15, 14), (46, 14), (35, 33), (35, 34), (39, 37), (101, 37), (39, 38), (46, 38), (43, 41), (43, 42), (46, 42), (46, 44), (47, 45), (109, 45), (67, 65), (67, 66), (71, 69), (77, 69), (101, 69), (71, 70), (75, 73), (77, 73), (75, 74), (77, 76), (79, 78), (110, 78), (99, 97), (101, 97), (99, 98), (101, 100), (103, 102), (110, 102), (107, 105), (109, 105), (107, 106), (110, 106), (109, 108), (110, 108)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 15, 77, 15, 46, 35, 35, 39, 101, 39, 46, 43, 43, 46, 46, 47, 109, 67, 67, 71, 77, 101, 71, 75, 77, 75, 77, 79, 110, 99, 101, 99, 101, 103, 110, 107, 109, 107, 110, 109, 110]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 13, 13, 14, 14, 33, 34, 37, 37, 38, 38, 41, 42, 42, 44, 45, 45, 65, 66, 69, 69, 69, 70, 73, 73, 74, 76, 78, 78, 97, 97, 98, 100, 102, 102, 105, 105, 106, 106, 108, 108]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [51879698563329]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 4
  | 6 => 10
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfa47489ff60bfc965719b1c250cf2625
  | 6, 0 => 0xb1606fc2b0028674a3f1d6578166842f63b4bd2f5aa7a783545d1be62c92a7901a971b4c0e741013
  | 7, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000888800008888ffff000000000000ffff00000000f0f00000f0f00000000000000000f0f0000000000000f0f000000000f0000000f0000000f0000000f000cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000
  | 0, 1 => 0xffff0000ffffffff0000ffff0000cccc0000cccc00ff000000ff000000ff000000ff0f0f00000f0f00000f0f00000f0faaaa0000aaaa0000000000000000f0f00000f0f00000c0c00000c0c0ff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0
  | 0, 2 => 0x33330000333300003333000033335555000055550000555500005555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x3244a0a992811d4c3104aa4188205
  | 6, 0, 0 => 0x325018818c940a006799281058c94082063250e1058c94082564a0820818c8105a06324416018c94082b6
  | 7, 0, 0 => 0xc9408206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5df7ffcdf7ffffe043ffe00ebaebc808203aea043cf200ea0e88f20f02dd759dfdf7f5df7ffcdf7fffffffe02080
  | 0, 1 => 0x7f7dfffffffffffff01f03701f03c51450c30c335df7ff808203aebaf3cf3ccfe0fc8fe0fc3aebaf3cf3cc
  | 0, 2 => 0x48a298808202882000c8200
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc30dd000003ffc003ffc00c38e3c0000030e00038f000c00e00e00f00cd34886cb2a0c30ddc4d357fffffc00000
  | 0, 1 => 0xfffffffffffc6cb2a03f03f03f03cf1c70c70c330c30dd0000030e38f00c308fc0fc0fc0fc30e38f38f3cc
  | 0, 2 => 0xccb2dde4d357cf3c88ecb2a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 10 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 0 = true)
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 8 := by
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

theorem low_111 : Lower dom_111 roots_111 goal_111 8 := S_111.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(28, 12), (29, 13), (77, 13), (28, 20), (29, 21), (53, 21), (28, 24), (29, 25), (53, 37), (101, 37), (60, 44), (61, 45), (109, 45), (53, 49), (53, 52), (60, 52), (60, 56), (61, 57), (77, 69), (101, 69), (77, 73), (77, 76), (92, 76), (92, 84), (93, 85), (117, 85), (92, 88), (93, 89), (101, 97), (101, 100), (109, 105), (109, 108), (124, 108), (117, 113), (117, 116), (124, 116), (124, 120), (125, 121)]
def r1sG : List Nat := [28, 29, 77, 28, 29, 53, 28, 29, 53, 101, 60, 61, 109, 53, 53, 60, 60, 61, 77, 101, 77, 77, 92, 92, 93, 117, 92, 93, 101, 101, 109, 109, 124, 117, 117, 124, 124, 125]
def r2sG : List Nat := [12, 13, 13, 20, 21, 21, 24, 25, 37, 37, 44, 45, 45, 49, 52, 52, 56, 57, 69, 69, 73, 76, 76, 84, 85, 85, 88, 89, 97, 100, 105, 108, 108, 113, 116, 116, 120, 121]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [137977922325516]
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
  | 0, 0 => 0xffc82ffc83f0fc3edfbe737de737ffffffffff9becf9eedbffffc1204
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00ffc03e0f83e0f8c731cc731cda3ecdf3f896c78eedbffffc0000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (28, 12), (15, 13), (29, 13), (77, 13), (15, 14), (30, 14), (46, 14), (19, 17), (19, 18), (28, 20), (23, 21), (29, 21), (53, 21), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (27, 26), (30, 26), (35, 33), (35, 34), (39, 37), (53, 37), (101, 37), (39, 38), (46, 38), (43, 41), (43, 42), (46, 42), (46, 44), (60, 44), (47, 45), (61, 45), (109, 45), (51, 49), (53, 49), (51, 50), (53, 52), (60, 52), (55, 54), (62, 54), (60, 56), (59, 57), (61, 57), (59, 58), (62, 58), (67, 65), (67, 66), (71, 69), (77, 69), (101, 69), (71, 70), (75, 73), (77, 73), (75, 74), (77, 76), (92, 76), (79, 78), (94, 78), (110, 78), (83, 81), (83, 82), (92, 84), (87, 85), (93, 85), (117, 85), (87, 86), (94, 86), (92, 88), (91, 89), (93, 89), (91, 90), (94, 90), (99, 97), (101, 97), (99, 98), (101, 100), (103, 102), (110, 102), (107, 105), (109, 105), (107, 106), (110, 106), (109, 108), (110, 108), (124, 108), (115, 113), (117, 113), (115, 114), (117, 116), (124, 116), (119, 118), (126, 118), (124, 120), (123, 121), (125, 121), (123, 122), (126, 122)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 28, 15, 29, 77, 15, 30, 46, 19, 19, 28, 23, 29, 53, 23, 30, 28, 27, 29, 27, 30, 35, 35, 39, 53, 101, 39, 46, 43, 43, 46, 46, 60, 47, 61, 109, 51, 53, 51, 53, 60, 55, 62, 60, 59, 61, 59, 62, 67, 67, 71, 77, 101, 71, 75, 77, 75, 77, 92, 79, 94, 110, 83, 83, 92, 87, 93, 117, 87, 94, 92, 91, 93, 91, 94, 99, 101, 99, 101, 103, 110, 107, 109, 107, 110, 109, 110, 124, 115, 117, 115, 117, 124, 119, 126, 124, 123, 125, 123, 126]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 12, 13, 13, 13, 14, 14, 14, 17, 18, 20, 21, 21, 21, 22, 22, 24, 25, 25, 26, 26, 33, 34, 37, 37, 37, 38, 38, 41, 42, 42, 44, 44, 45, 45, 45, 49, 49, 50, 52, 52, 54, 54, 56, 57, 57, 58, 58, 65, 66, 69, 69, 69, 70, 73, 73, 74, 76, 76, 78, 78, 78, 81, 82, 84, 85, 85, 85, 86, 86, 88, 89, 89, 90, 90, 97, 97, 98, 100, 102, 102, 105, 105, 106, 106, 108, 108, 108, 113, 113, 114, 116, 116, 118, 118, 120, 121, 121, 122, 122]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [131354981368065]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 57
  | 6 => 557
  | 7 => 1906
  | 8 => 945
  | 9 => 51
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfe108c81f9469fe5f8284e78f6e6e7f9f52eaf9af434cec6e69a716fe2e72d5de09b8437def171eed96dbe68d9581e35cf78bcd6ccb1a9d5ca51fe64c505d70abae4a8bcb7fdf849b641e04cb5a85fa2b5a2997ca73cd6899ef193919c56271997774dbd9737463991f18c9e8f3bf43a80557aa670d2447269a863f65ec73d625e43d53c53d36ccb4edfb10b47e009434380cadd4295c048408eddf13678ac55355905c934d229fc30acca0e2914196426301f69242ab074230fa7021f3077a114bb8fd0147c9afe1078cf960ca9742707b5b31405a391d604bf607f042cf7eb02cf17c7
  | 6, 0 => 0x193964d818ba4022189d26ac17f6bf5a17c0fc5e1758a9a5163a8889161f33e015d18b2013797a44133958aa1338836d13261100131af04a1309f06b12c18696128486511249838611d6755610e2eac6108327af105787f1102154470f3244b40f2c7e8e0f078d330ee1e7850ea556f00e92def70e7b121f0e6e9b9e0e06f0080d80ad950d77afe80cf95e9b0c08e6dc0b2b52fe097cc4f808f4986f08c8300008c59da1086069f70799517a074e8c0a0705cda3066a1ae40636d5e6060addfd05aa0c76053a95f804b034fc041c511a03f17a4d03eb20ac034b198a02d2952d028aeb83027761ad023cb44901c349c6014881ab00f276ca00cd08ad0093cddd
  | 6, 1 => 0x39b9ff5338700d1b37bc2d403754e8923752948a3728e7b335dacff235206664348730013414ee383319af6c32a64fd832123d923129fa7b310ffb9930d6b87e300844013003bd402fa076e92f8a74382f5263762f0262182ed440812d5c3b9d2d0ce1b52ce30cbc2c81572b2c0753bf2bbcfcff2b467c192b26f34f2ab7490e29f07b582953763e2925bac728db3efd28913aa7285d3362275e69d926f3507026abc00325caf1cb24fa9c0524cde518242a8f6323dbe3762353cc7822de8b6b22a5035e2040622e204043df2021a95d1ffb71911ef69c681e349b7b1dd001391d78fa911d666f1e1d2d84ff1c3c96c61bd5a96a1b7b9be91afaef751ae074a8
  | 6, 2 => 0x53aee4c05362d99c52d084f751f3b0d45124fc1f510cc50450a9943d506da51b50693abe4ffb02534eb894ac4e9f02c54e1481734d1861db4c1573b74af411ec4ae292e64ad5ee674a7b21134a219f004a1b047f49bbcdc44997689b49399e2d4907157e46df368b46c87e8846ad7c49469bf1b245bd25de45bb00f144c61ccf443cf1bb441ee50344125bab43f2361a4360a4d042cf800a4291294742774c2b423c73854157606e406068b1402456814017ade93fac89023f60e7d03ef94fe43eda86953e21b8813e0c10933de6a1a13dc851be3d0aa2b53cda02393caa37dc3c8355e63be8150f3bd60f5b3bb2515c3b8d7df93aa6ae903a2bfd123a256949
  | 6, 3 => 0x731f75ed72788645725cbe2971cc0b6b7126cd3a6fb726226f72e7c36e95811f6e722e266e4639c06e28dab56ca1c7bc6c32d5bf6bc3dcf86bb35aba6a3d99066a126f966a09862f699bbc43697e3892695f1c0d68bd08b8689965e667fe5bfa67ea770b67a4124966cf6d996619f7a6654fbdde643d0f9b63f0710562f03e386296691c622b5356613f9826601647bb5ff9eba35f9fd1085f90d3e05e0cd01e5e09a2eb5e0223735ddd8f685cb52d155bf97fd65bc0a1a75ba95adb5b7801755b55e17a5b0bcb5f59dde36e594b17a559461644591d4345591270ca587dc368587b566758442958583c6195579a719355f1f0d755aa6da354ead13454ceb478
  | 6, 4 => 0x9042e2739039bb518fc6cc518f1376b28e942b6d8e6672e08e5c0f0e8e2cacd98d9108828c0188a48b9fcfda8ac8df448a409eaf89fa89518952813788a97d45882c48fc8817756d87abd86487a797af87065ceb86b9348d8603c3918560a040850be41c84abc051847c0abf844ea48883cca90383a3e809836b2d9e829dfe768150fa3180d6566e80a926b58000d9a17fb0b94a7f268d087e649a147df2a7ed7d8a1c037d48653a7cc49c807ca7c98d7c8466947c0b3de67b5fb28779f95ca079f015b979a28fa87918cc6078919f367816739176c41315766c85b375fcc601755eeaf374b256d0747f5971746c90a573b6049073985c85737acf9e73598908
  | 6, 5 => 0xa3aa39aea382b60ea34ecff6a31a9467a2f5f860a282f5c3a1991fada171ac69a131702ca129b481a104bd1da0ffede0a0ab27669fc5adb29f554d2d9f16c8ff9efc32079eca8ef79ebb56019e36f5d09e2302d09d4fe2be9d38fe5b9ccf21899c92996d9c927e119c7b12b19beedfb59ae0de7f9adb27529a32dbde999ce08e993d60ad988c6dc89866b7c4985e910298005dff97bfd47d973c894996a151959641cfab963d65af9610bd2095c314fe95acf892954c409194d30aa294b1bd119462ec5c942518dc93e9fc3893ccdbc4935d59e892e0649792427144922b505b920eadaf9208b78191b33779916d1130915a94a6910d80d190c7cc7c909390ed
  | 6, 6 => 0xc4009e3ec3c1bf79c39a7cdfc35b0a7bc31143d3c26752dfc011ba38c0048187c001035dbfbd0de8bfb411f6bf0d0e01bdb28bcebd332547bcf39a71bc926b5bbba999b3bac4eb08ba9c7a91ba75ee9cba62c91bb923140bb90d0d04b8bc46c2b8512274b7fdf849b76efb1fb75d1150b6f4ad39b5f78649b5a31e0ab5675245b4dd93e1b47ab659b460c0ffb320ba3db3009db9b2d330b8b2b15729b28fa244b255ebdfb1e30e21b1c92a19b01a15f8afad2578af55b3a6aed21675ae717a4dadf4fb33adbb8837adb7eabdad682a8dad5d51ddad5401d0ace48472ab92e2bbaa1a3c2fa9e11368a974dee3a83de78ea77f2f69a6fb590fa6f9c3c8a4d60dd6
  | 6, 7 => 0xe65bc748e5c877ebe57ad6bbe51b4e22e4c81e46e4798838e4592b55e35b391ce2b15a28e2ae027ae1402f34e0b36d5fe0a272b6e0741cc8deff8509de0edc16dca3fa1cdc86047edbbf0498db391650db057d81d96a81b3d92d38bbd8e66f6ed8bb77a0d7babe03d5b0c007d58c61bad469b583d3d626ced3417471d2a7abead289923dd218b7f9d10250edd0d137f9d07111afd0521343cf78bcd6cf5de386cf277d3ecec32db9cdd59d63cd98ab2dcc74b111cbc3e11ecb87d89ccb3ea024cb09b958cac14079c9ebb890c96e4877c8f5d51fc8d86484c8aef629c8160cb5c7edb194c74ab350c6b9f05ac5fb026ac53009ffc516a5bec415413dc405e489
  | 6, 8 => 0xff6d4266fe6e814dfe6051a9fe5b65b2fd7448a4fd28a053fd156ba1fc962002fc1e5376fbd3efe2fbc45c8ef9b91852f8aa162bf8284e78f7d70ee0f7d0247af70e6765f69bf196f646d593f4b6dd7cf4616d0cf3ee31c6f3e9e0dcf2ec3759f1868883f0d548c9f003e809ef828bf0ef0d07f8ee1ae6a5edf029aded72c9b0ed432ba6ed2c17c2ecf4d4e2ec16b563ec12a23eebb1df0fea767f5eea266cabe9c876b4e93d658fe83d11bae7d29980e725530d
  | 7, 0 => 0x94abd0609380fd4090ada0208f275e108ec678308bc738e0895dd17088c6e8d0874ffef086627850822b4a30814569907f6e68107e3bfd10752c67507515ab0073a39c7072f7f9a06f20f9f06ba589d06702c4b066a7dd50657949e064302cb060a6a3f05eb174e05d6b1d205af99e505a4cc09057cdf8205016f4504f14f0b04e1b3c904d04f7504bc783904af6a070493437b04618bba0442ac630418bc7804086b460403415803c5e4de03c1be2e0395eaeb037872b202b8894002a8b1740269bca20257a05d0220a75201eaee5601db182601a196cd018456da017438c900d441bd00c2b64000b5ea5000aeb9460091e6530041088b00343312001098fa
  | 7, 1 => 0x1216c99f11f4567611b81b061189fc1d1187dd5b117b2548113d029c1132116d10ffd79210ffcc9c10fcc8a610b8dddf1092f7cb104b842c1019c3b40fbda5f70fb5417d0f71f5be0f41c54a0f24f2570f0ee0ba0eea72820eca382e0eb2f4710ea54d3e0e986e390e8866b00e4102120e2abb750e150fb00de4a6170dc19b8b0d77f2e00d1d99450d0c48db0cd142340ccebde90cc30c690cba61280c50b1400c380ff70c08e6dc0bfe21200bd197cd0b81e4470b7efc6a0b7620ce0b54a11c0b530f2b0b4b99890b45c2f60b1ecf380ae7b09c0adc7d3b0aa9374f0a87d6f70a7bd84b0a43a2c80a35e04f0a0ca19909ec861709a7fe710977b66d0975d7d2
  | 7, 2 => 0x1a7a2ed41a64ce491a4debbf1a48036e19dea58d19ba42f419b0e46b19a37236198e669919869dbf196cb1961946f2fa1931313f190ee44f18ed16f218a97400188f621c184374611827dd851815d58d1805d5a417f3691517ca2d3c17b089701791d5471771e381173c70e01728e91b16f21d4116bd0a5916b68a4c168978ae1676cbd5166030cc164c7bca162cf8f715ff762c15d705b51556814515337ec5152fb4ee14f0c01c14c0bcb214a8a985148bf730146ac20b146436991423d81714217ac01349b9ba1338836d12e2719812c994d312a3aa9712979c741268587c12663008124f85dd1246b2cf12462bd412373fbc122f385d1227a3eb1217d218
  | 7, 3 => 0x22776461227713f922211296221fe48121b0ac8821a30c4a219552502190c731213bbbe820e5525020ce2b7620a9d5a320a3afea2086e9f0207c9ad7206a9523205cb7cc201b7f3d2014f6c6200e314c1fec59ca1fde259f1fd8fc7b1fc7eeee1fc761ff1fc12f9d1f84e77c1f3b29621f0ac2481ed7b4ba1ec5cdd51ec544181e99ebb21e4bcef71e4453c11e3357a31deca6731dd253aa1d9e8e0a1d690e701d3c2d0e1d2f111f1d12d7d91cbdc7791cbc460c1c8e841f1c8b86761c2f01eb1c1b4f211c0afee41c0a08131bf5e1041bea0e941be51b771bdb16951bda33fb1b9361861b7c409d1b7989181b5428471b02b2151aee9d1a1ae869901aa5aeb5
  | 7, 4 => 0x2a4d2dfa2a30658a2a26d4ee2a1d15ee29f5790029cee35129cea10f2983d35f297920bb2953e815293cc1c128e7c89828e7344628c02a9c28ab0abf28a985ec28a63d6f28992fa027b73d882799272d2794567427905df5278b98af2757fe68270c584a26fcf1a226eefae126d8138526c263c026bde4b62694b278268f23da267858ab266d1289266226d12650a4c82632174b2631db79261ad7fe25fbcb9d25b8ea7e25a4f329258e4f99258bd4d225828054254d36b0253df685252bac0a252643b4250e7a2c24fa9c0524ea8d71249ed5922461f7992460eddc2413eee123ee75f823daaaca2383cc2023759da222ee679722b6e41b22a5035e22853e74
  | 7, 5 => 0x32abf5b632a63d7232836293328181fc328068bb32794d9732420eb33235c4fc31d099fe313e1e9630e893b330b8831f30b41e9a30773b9f2ffe65202fee56932fa440a72fa1bc442f2ce4cc2f1646cc2f0fa6db2efc0c8a2ef31ebe2ed47f692ecdeb442ec12cfc2ea2529b2e958a972e93880f2e7bff952e6c087f2e50538c2df7d7e62de2370e2dcb302e2d725bdd2d5efba92d58501c2d147ac22d111d5c2d0ce1b52cfdc6012cd4ef392cc663a72c5edd722c0bc31d2becf9ce2bc41b672bbfd6c32bbf38c12bab9cd32b8c9e672b694c2f2b30777a2b1d94122ae519a42ab7f9b42aaf75172aaf2f8a2a9d14172a994cca2a95d5372a8cd91e2a8c35ff
  | 7, 6 => 0x3cafc4243cabcc2d3c7aba583c6fcc513c58ab683c3b3f3a3c26095c3c1464d73c0edef13bf207ad3be8150f3bdd40a63bdaeb8f3bcb07e53ba429603b94d43b3b472e163b1a1a5b3b09ebd63b0067963a68f13b3a56ecf8398d3ad0395d73d239529d453949673a390c942a38d0a8e53884a06e38660cc7386257c03816df6337c4f9ff375336a0374ea22036e85c4c36b91acf368252be367e3a47367c44823673a174366f70bd364f266c364414c6364008a536276278360fe99035cd2ae7358211e235001e8d34e7a19934cbf7543437b0023414ee3833f602c433a2557d3397423e3374073f335a973e333fd06c333eb39532f7a62632f5492732c1753a
  | 7, 7 => 0x4674f04846516fa546163cbf46113a5945f6743e45cdac0c455371ce4537fad144e2327044aec7da44ade369446036eb4433d44b442bd23f441e1f6843c3903843ba12fe43a59f1d439e2ebc437aad9d4361a93f43587cc743525bc6434123f742e5da0542aa1d8c428bfec142843a2242632043424d1e5142315828422a4e42420d370441e9cf8041e127b141d2ae9741b556654163bf0d413538524128b8584103030f407c8821407852774062af3140383abf3fdd1e233fc6596c3f9b7e3c3f93b6793f8614033f349b523f2839c23efaa1fc3ecc1c4c3e95c4403e4b1ee13e43a00d3dfef4a93de310673d5008e73d46296d3d28969b3d0fd5443d00d7a0
  | 7, 8 => 0x4f5f0e344f4bf2ac4f4815b24f28bcea4f246c004ef6cfcb4ef48c984edfaee24ebea1d94eab5d3f4e93473a4e7b94954e6690584e520b5f4e3b135b4e1cfbd54dfe51f14deb8f024deac8fa4d9827f34d77ae3e4d706c1e4cd6719a4cbe08404ca853ad4c81eae24c761c6b4c2270ed4b738f9b4b34d0164b3064a84af02cde4ac5b9a74abd17144a9e4dc54a9b4b264a7b21134a5f2ddb49da3a1a49aa68d14984fab44982a83a495571c948ec7a8548e1b98148d1af4748ce69e548ad54d448a0f85a4896ed0a489698e4487db6ca48471d164831d79c481e3e9847b4accf479cdda9477ff63c47037c1046fb609946d8366846a86dbe469bf1b24679b9b4
  | 7, 9 => 0x58f12a1558d6503158aed3c85871e1f6586d173958632b77584ff6c5583c19fc57efe95c57dd024e57c0439457bf7f3a57ac2f9e5795859a57500c3f5719d89556fee7b256c51a705691c8b05673af0356389f9c55e8acb955cf86e7558e6c9d557fb60a54f3a376548918885428944e53e84be753e2c5295397152b5375fe3f5362d99c533ca8d2531b31dc53119a0452eae2e952d96b4252bede43526bd34652313ac051d5205c5194edea518e3a935180ed0e517d8fa85169c47a515b7ef15155cf115151dc1a5143c95d5138b716512e1e7d5116d87551063bde50984c77506a8aee505ecdd75014689250145d9c50067e1150059af34fadfde44f71f562
  | 7, 10 => 0x612af0f560e4979a60d8711c60927ba860801ec5606bfc4160504ce8603bb37360109bac600bd98f5feac0205fe8db155f9603775f722f0b5f56dc3e5f2c05715f2460f65f2333165ed760205ec5ffe55e85a4ae5e74c5f15e2745f25e0f23d95e0501665dfc1d035dd1ec855dbc4f025da43b845d81b6995d3e69435d2738d75d0f88c95d0ea0995c830ccf5c8038c55c316c4b5c2b24d75c09abb45bf685265bf3cfaa5b73dee65b72c7095b11a47e5b01758d5ab0ddec5aa7cd8a5a7c5bdc5a56edbf5a53412f5a25d2055a1db2ef59ff99ab59c7dc1a59b50b98599adccd597c137e59718cb4596814c1595f39e2595413e5593f69f95934d812592f7138
  | 7, 11 => 0x69d70fb969d59c8969a23d036989bf9f695a219569201d3c691db11f68b23b0c68afb552689b9a46689172456884795d6863a4fe6805d10f67fb20c567e71fe967dfe6db67dc0ae867daed8f67a5568567a26e0d679e922067608054674555e2670a92a766f3f5df66ec8d8266cf928f66981f406697757f6632e030660b6b3d65e4323565d6f4c065a1aa9e6586908165397e876524d4b464e4a61b64b2fce3647e4f7464717edf646d9c85641bf1646407f0886402bb2463ff1e7163d279b563c9abfd63c031b0636292ca62f9242362e9a1cf62d7f9ca626b66f5624f82b3624058c7622b535661fb5dc861f8f8dc61cec2ef6171610a617088556145a553
  | 7, 12 => 0x7570a549755eeaf374e85d6674b256d07480cfe87473effc7419139d740cd95c73f4cb4673d7b1d0736539ec72edbd6672d43bb3725cb801722e46e5721b8c0a7205036b71f932857197f393715ce67671492cae712d486c710c164470e52afe70e28eb770d0d3c8708c04e07001187e6fabdfc36f7041616f646c246f33a72b6ec311bf6eb8d1a76e7d88a06def1a866de910696dbbe2b16db63f1a6daa1b976d67873c6d59ea0a6d035f566cda83836cd8ee756c8a5b1b6c1b2c206c0315356c024a6a6bdcb7e06bdbbe3f6bd795376bd368986b9d795c6b9213156b9178b06b5bdf6b6b50f7ef6b0d303d6a6ccfd86a31dc946a1c89146a1c72a969ea68f5
  | 7, 13 => 0x7d5f779a7d58310d7d4c2e8a7cd6ae767c9432f17c716c6f7c3d279b7c10c3197be1250f7ba0f18f7b92d5907b3f20127b35fcb57b2fabfa7a66ea557a63a1577a4b421f7a31278c7a26390b7a12bfaa7a0a54f479f328a879e783ce79d81bbe79a807f879945916799316cc7959983a793f96427932d10579298a19791fb0eb7911f3f07907e91678b385b578a0fa427886a7e8785df83a784384be783db8df782b5af077fb844e77d0a06477c7138f77be808d77919002779110357787a42877564bb977322ee876e5fd0376ba1dcf7630120a7601603675dbf21975da528c75d861e675d636c675d00e4175c2415d75ad584875a260a675904a58758401bd
  | 7, 14 => 0x84b7257384b54a5f8496e31e848e0162846045eb84554d6183f17b0283e9d2f583d8973a83d55b4e83c1538f83b3d10983af9dc38395fa128387904d835ea097834634998323c835831cc392830044b182f22bd482af60f182aa077f828103d2825e0ec982327c36821b1fb981f845f081f6410c81f4bdf981ba4da8815e656a8112bd1980a9af2980980f6f80761e00805f57a7805cd3f880380e3c8022d5608008703c7feff27a7fc054707fb9bcc77f7740317f651a877f620f797f4627427f2d3d937f1d50387f0541c27e36f1407e1e0d947e19168f7e09bf007e0696477dec983c7ddf8e827dd4870d7dc6b32f7dc0c5337da335187d9758807d65569f
  | 7, 15 => 0x8c4fa5918c4a86bd8c384a368c36411c8c3351a28c2d62ba8bc699bc8b3524d48b21f0158b21d3018b018e928af8dd748aefea698aea54388a74a4708a0f527589da4aa789a4f14a8973e9a489524669890152ee8896c6c1888863b088721e30886b90bd885711bb88476cd9883672208822531b881d97e087e6404787db971387d78fd787cf051687a8d570878ce39e875bae1687586cf28735365086a0171786953e188694873c868e90528688471486820878868043c5866569e1865b1826861630e485f583bd85f1d43285f1d29685a43d0585a3ed95858e4ab485516362854d7a54854461d38533bff685329e7185325e86852b067c84edd7e784df25ef
  | 7, 16 => 0x93aa983f939a84ed938c4e499347b7de934384e792ec75dd92cc044b92ac29d2928f73b69273bfcb9258b8649240c041920424a69202c2b591f10cce91e912f391e8810f91e5d6b291b24d65919b487d9199fc13918535209160b73391560a8891549cab90faa97290e37b6190cc33c790bcace7909f7c4c90992a66906f878190332936901df0a68ff1716e8fe67b148fc1bb258faab6ae8fa5c91d8f9568fc8f156fc48eb3d8838e8686628e57214b8e56c8028e4a8ecf8e44e05a8e3622238e31ceff8e223ead8e112fb38dfb15f18df3f5888db6af748da15e9c8da090648d1a424e8d1610488cdeb5358cdc65038cb24cc68c8b7f228c6793118c64859f
  | 7, 17 => 0x9bc8f8989bad09229b71092a9b4558ca9b20331f9b07c20a9b02a3d69ae145809a85bf649a5a1d339a4f655f9a4a44089a33db089a1511b999f209fd99f0740999bc5e8a99bba7e6998ff0809982f66d996fd4f09954cfb2993a630599212cc598587d759846462f98452dd997ed280797bde10a97acbdb197662969975236d0970ba70b97047a5c96accacf969218bb9687521c966ea31796671254965daa89961fefa2961636ea9610bd20960a1a06960465df9602e4ce95c8425495a3c70c958dde639575994b9560d434955ff46d9551302694b41c9b9441a4b7943093a2943088ac940bb4d0940b710d9400899193f5d1c193c5aa7593c53f1393acbbf0
  | 7, 18 => 0xa579b2b4a5368860a51ec3d5a4f658e8a4c4f6e2a46f8489a46c77f8a4655b54a3e58e57a345b2d6a2d4b0bba29e7d11a2939595a291260da28a4511a287096fa20309aca1e8076da1e2973aa1cecdb8a1c4a359a1a8493ca1631757a15f104fa13bc272a12ecd69a11191f4a10d89dca0f7b102a0f4539ca0d667bca0c6a2d0a0801229a07ca705a044e192a04185529f777cdf9f65b8af9f5a37549f554d2d9f2dd7079f0bcb349f09f3af9ef5815a9ee738e69ebf4db09eb96a409eb466349e9d21889e9b2ff49e3dc2b29e36c5729e0a0b2e9dede79d9db1d74f9da024139d7fe0ee9d1992669cbca1149c8743729c542b6c9c2f45089c1267809bfd8281
  | 7, 19 => 0xae9c01abae996afaae54042aae46bcf3ad89a750ad6b499bad5428b2ad52ca0facd6b1bfacb8afd5acab0d94ac564c50ac52b293ac475028ac16f3faac05e740abe58abcaba8303fab1a4f76ab00f988aafa63baaadb483aaac4f57aaaa44f9baa6898b7aa5c049caa48a365a9fabd00a9f31fd0a9d98de9a999d69aa961c74fa960d11da95ccc89a923d7a4a90ee949a905190aa8e4b8cba8d8ef65a8ce39c2a8cad7d9a8ac455fa89574a1a890d603a87d2b2fa86f5cd3a86871caa8564541a852ecffa84eb3eaa81b4981a814ac29a7b2a6e5a7b02b46a75b79efa73b2015a70b66daa6c8a831a6b5c5a1a69eee82a67cd53ba5e2d217a5c41861a5b70c88
  | 7, 20 => 0xb78e6097b777c4cfb75de3ddb73b4e74b73af671b7340afab6f5ea46b6b87180b6a7b82db6906c9eb66649dab6465683b5b41ea3b55bb435b54b38bcb538a613b5186e92b501560eb4eac7c6b487030ab45d2689b37eb47cb3540f91b3048b6cb2f2f8aeb2df2d80b2de4f3db2d73b2ab2d4fcb7b2d330b8b2cd8a91b2c17836b2a1db38b27e8000b2789a5bb218955db2053b79b1e8ccb3b1e22ae9b1c646a7b17be717b15d7dc9b1227ec1b0f6fe7bb0e4f8c7b0c6a263b0b8af4db0a4bdffb099d506b07fffe4b07dc9feb07466e9b06b73f1b023b70cb0093f9caff6235bafb597fcafb58d06afa095e0af875fa0af6e00deaf489187af153b88aea20834
  | 7, 21 => 0xc01dacb4c014774ebfe93644bfc77b96bfba1f23bf9c6e22bf8c0a66bf8a0a7fbf812f79bf779abfbeed9c25bee998a2bee675f9becab730beaeeb6fbe8e421abe4bc697bda6d551bda3f0e5bd962828bd816734bd65de7abd280bd1bd2482acbd18fb95bcca3da1bcc14c03bc7a234abc76de93bc5a29e1bba1f346bb70eca8bb30784cbb2bac97bb0557aabaf17c84bab25457bab069ccba97fc73ba879447b9ff00ceb9debf41b9caafc8b9c9ca5cb9a02ccdb99cdd83b9711bb2b934e840b92198a4b9181a8cb90a832ab8bc00e9b89a4bd5b875425cb8714cc7b86cfbddb864182bb840ab8db82ff1ebb7d3b3b2b7b89e03b7ae08a2b7a3eb08b7a1f54d
  | 7, 22 => 0xc72e71cbc70e0684c70007e1c6fe681cc6d4cfb4c6b99cd0c68d27ddc671ebdfc66168f1c5bcbad1c5bbbe75c5b6bb8ac5855b67c579fc28c578242ac56630fac54cfabac5390551c5148c02c4fb06e9c470df7cc44a056ac4166bccc3f793dcc3e357cfc3daaa7cc3c1bf79c3a172ccc3a04ddbc3936b41c320d880c306fc89c306eabcc2f19c4ec2e36caac2de9d6dc2d5e48fc2c4a35bc2bf0205c2906b34c2465687c1fe5254c1f0e1c2c1ef4465c1d4f210c1d0be67c1b5437ec1b26e84c188410cc18604b2c1745c1dc16769f5c1609695c1080f17c0f4bf7bc0af06f6c08a4902c06d72acc05952abc0584cebc04b40b8c03b4382c038cd43c0219fb6
  | 7, 23 => 0xcf1008b0cf007eb0cefde20dced50b03cecab364cec118a2ceb9b6ddce9f4f3ace94142cce5a0111ce4fd9a5ce2a00c4ce143b7dce0d0bd6cdf675b7cddbf9b7cdd53e1bcda6a793cd97494dcd8a3fd3cd88a925cd787ffecd679067cd5b1d0ecd4b4b01cd446402cd06968fccfe52ceccf20270cc9c318dcc849b0acc6544b9cc1c9d92cc057ca9cc026b57cbc3e11ecba89c1ecb97b22dcb939061cb807fa2cb77d926cb214f4fcaf7e433caed35e5cac95351cac62f30cab28e00cab0b24cca9be243ca9228dcc9c57a67c9aa75c4c9a742a4c952a32ec945605bc9004430c89102e4c861f688c8390534c80901c9c7de7f0fc7dc52e0c74ac196c740bcfe
  | 7, 24 => 0xd7c03cc0d7a57b10d78d0b6cd74b9fccd745c90ad72631afd722c14ed7224e60d6ef5483d6e6c563d6d2720ad692a19ed68507a9d62c4745d60f97a1d5f4d95dd5ddcd9ad5723b89d54ca8d4d546057fd52ac7ead4fc1c9ed4f474f5d4dd1accd4ca1e94d49a808ad46da0e1d45b1f47d457c1e1d42cc379d40d082cd3e51f19d3cc1155d3628168d326d0a0d317b4a8d30e7a80d30cbe06d2dd116ed2ccc018d2be95b4d2a2b172d2a0df49d281e777d1fe9e39d17874a3d17678aed16d7973d157af5fd1154594d0e5aa67d0d92e05d098286ad063ca6bd0457a88d001743bcfece1f4cfddd77ecfd8faa4cfb5034ccf9b1b1bcf87cb7fcf407144cf272d15
  | 7, 25 => 0xe08ee820e0466f40e02ea024e00107eadfe64b75df8152ffdf78a1e7df752a01df1ec6a3df186f9bdef5e825deed5ac8de97ca1fde6b731ade081068ddf1c139ddd8899addcfe1e2ddc80034ddbaec33ddb2d0bcddb1a165dda7b50cdd6ea5dadd568e15dd30330add1d346edcf96077dc8699b5dc58bf9fdc3e8f5edc2e461edbf4f892dbe5464adbde5705db6edc8cdb6756b3db57c61adb2d59dedb20a56cdb15adefdafa634bdae8fa02dae5e63fdae34262da853ce9da76ec8dda61182cda412c30da004dc7d9fa87a1d9616ea0d92f797bd92534e0d8db6425d8cb9a38d8b8d13ed8b0721ad85c3f6fd85bfd9ed83a4ea8d83898e3d7ff27a4d7e254b1
  | 7, 26 => 0xe96737fde963fb27e8f7be60e8cb93a6e8a2ac88e89fd68fe87bdcd7e84e4ac1e8281420e7f5accbe7e61875e7dad2e7e7bdd7efe79d2dc7e7876fb1e755db56e74bdd42e7474c9de74256dbe73c13c8e6fcdd80e6f19e3ce69c1567e6296585e6231527e615701ce6036a68e5f53b92e5bec2a4e57b29d3e562cd62e560b635e545992ee53304b8e53031e4e52f7a1ee52a800ee529b4ece514bc35e51490e7e508af4de4d4099de4d3fea7e4cb9d88e485ba91e47ff537e47254f9e4137ac7e3fe676ce3d9d697e36cade1e35b4f87e329c42fe2eacde5e2e37376e2e25028e2d0e788e2b9c69fe1ec4039e1843e2ce141bf2be135bd76e123dac1e1106d36
  | 7, 27 => 0xf1290ec7f110260ef0febeaaf0efa983f0d789b2f0c94cbff0b53a11f0af8180f0a2ede2f09c7637f09ba2f8f05d8cc3f01f84e4f0140389efadf9beef707ef7ef52a952ef1f004ceeeacffaee9f484bee5d2287ee5af4e4ee587d50ee27b5ccee0badebedfc8c5cedd6913fedb1d2a7ed88f429ed6faffaed4b5bdbed4938d3ed0988f5eca73074eca7257eec951fcaec5b0c38ec470c6eec2b2944ebfefb4eebcc5656ebb5356debac8d46eba35667eb84bb7beb7d6d97eb744675eb7038a1eb50b2f4eb48cf31eafa1bbceac15222eaa26e6eea86bbddea4e0cccea4e01d6ea3b138cea2c7e8ae9f418f5e9d2a346e9c03c40e9a9c4c8e9930e60e97b99cc
  | 7, 28 => 0xf9882daaf97180f4f9632c00f95d8df4f93690e0f920c278f910a0cef906f2d6f8db926ff8d30d21f8bebf7cf8b068fff89c7396f88a6de2f87c35dcf8458c3cf81f142af7dbdf85f7cd0935f7aedcd5f7a652a3f78cb81cf778a92bf771dbe4f75b0d17f75b0221f743a5cef7296ad9f6abdb76f6a5a9c6f6955893f6393c69f6201c94f61b69a3f615b276f604f7c3f5f80290f5e18264f557221cf55246cef5284787f50fedf3f4dc82a0f4a87c20f48dc47df477ebd1f4357674f417d57ff3e928d1f3d57e77f3bcc0f0f3991c26f35e7998f357e252f35013a3f33ae923f317eeccf2eaf353f2967310f21018a8f1927c23f1910b3ef17aa4aaf13b674d
  | 7, 29 => 0xfff55aacfff47b90ffd52eb8ffcfb59fffb2aaa9ff8203acff3f1500ff27f417ff0e5f39feef9323feea63a9fee4c4d2fedaab08fe5cc6a8fe5bdfa6fe4105c2fe38c2abfe0bbef5fdf6a0d1fdda327ffdbd80e7fda971a5fd28e004fcef2995fce314cafcc303c7fcbac1d0fc8f9860fc7a2c85fc699d43fc643fa5fc3f4841fbc97687fbb3eaeffbaa49f4fb763187fb3a3c78fb3a3182faf53487fada76a0fabc287efa89f122fa811c20fa7cb045fa7ade33fa77bd7cfa6b5027fa61d661f9ff19d6f9deadd5
  | 8, 0 => 0x11aa665d10fb98ac10cf47f710c681c9100673930ff8af050fd78a7a0fc3b1df0fb337cb0e6d5e210e6cd5970e0815b50dcb36fc0dadfa5a0d82bce40d552f9b0d4abfac0c79b1800c5d09e50c51f0e90bec28f30ab590720ab35a530a7b81a90a7263da0a6e173a0a6a608b0a39349c0a332f510a1fa6d609de22d109d68ccf09c00ece09a77f170977b66d08f35af20819403207db97c8078c2302072f7f9a069910f8068a022605dedabf0540d19f053879fc050fba7704dcbd2404c063540449746d03b7b653039fa6b503175a5902c61e3b029f3d030262d47701f78271012c9525011ae94c00e490f200e34df100ddf2a300cfb35b00be36b100274461
  | 8, 1 => 0x20d44a1520d3f0cc20caa210209f6777207832041f598dcd1ee4394c1ec5cdd51dedaf2f1de7d8d11d80e1ab1d4ba48b1d29cf891cf51ab41cb620801c4f9d401c429a3b1b7a5e6c1b5837d81b3c53961b23c1681afe2ed51ac0a6871a7c35811a69146e1a64ce491a53f0ab1a512f1a1a23b7671a1f54ee1a05425419adf7131991200c194af0fa19056fde18fd6c8f18d249fc1804c8c517cf33421796d8b617200d3a16d17ef2166637bb164c2c8e15ecdf7b15d593211526407d14e4c63814643699145035bd13b9b299137f559c136fccfe13172ba712f6841612d340b4128c14af127e0843127d6c6e12413e111240e4c8120c5b7312034bf411f2fca4
  | 8, 2 => 0x31cd2cc2316461b031579351313adfc030f503c130be63352fb62c572f407caf2ee480802ecb0af82eaf12402e615bc42e5ad0f42e4d59812e47492a2dbc729b2d85324f2d0125432cb9b1a42c59084e2c296a442b7606152b1fd4852b1385c82aef8e702adb030f2aaf2f8a2a709c152a6313172a4383fa2a2fc90329d9da5e29cf5f9a29c1469029bd37e2298a64c9292cd5a028e43b1e28a63d6f284eb3042770017726ce1b8526babd89263c19f42629e4ba2617efd525ccb40025b8ea7e258b0893254a64ef25050bbd24fa9c0524ebbc0224582c842406283b23c8f7f1234f5f7923190a3322d155ac22a83ace22873e4e224ab5592167a44920d82666
  | 8, 3 => 0x423158284210a9cf416b83fa4129e34b41063c8740fbaa5140c7e70740bb737440b45a67404f1c0b3fe11f963ed463d33e95daab3e8c01063e5b36bf3dfef4a93dd5d1c13d7e9bd03d5b38783d421e443cead61c3c82caf53c5a87423c32dd5e3c1a0eb13c0edef13bfeaee53b6409d33ac240543a93fdb63a91b2743a5d6d8d3a18cd323958a0f3392c4c5d38e1339038d0a8e5389f56f0380a9b59379bce5137839df3375cae673758d8c136e85c4c36c21e2336c157f036b8da2f36b7a7573665029135758c3a353ad8eb351f28e73517af4534fd8f94345e83af34282aa83415ef4933eafd3e33c660013396ca9332f7a62632a511943255c9aa3229dfa7
  | 8, 4 => 0x549db724547a381d53c3176a53166aa953064a7252f4ce4052d9dbb352c7434051b693ab5155cf115091ad404fd860234fadfde44f7dad274f7001984f47666b4f3dc68f4f23b3f54efcab694ef8d9b44ee200f94ea4dd984e37e7e94dc826234d1f0d0a4c197ce34beff0934b7de2204b4e8ead4b3b30b14b035ec64aa6d8864a46c8134a3e12424999d4f8498e80824982a83a48dc8e6448c49ed047eda46b47ae6e9e47aa8650479eb2bf4747e7a84729fcca4719203d46e7186a466ebc01466163ac460f732745e86f1a45e81771455463f44553225e455186bb454ab35b44fac76444fa1db344bce07c4328eb0142d7b8eb428905764273a13c426fb33d
  | 8, 5 => 0x658d4dec6589e6d0657e3cb1653f8376650d0185650b7181648b31c7646192be640b0b2163edca6b63c6f9b16310ce0162e4a82462d211796256236e61c4ca0961b9fea861aab76f61a508f9615fcb7161437d3a611f4c9560de9ed7607f220d5fe8db155f7d37875f42f66a5f26e47d5f0070025ec4e5225e76f40d5e48a0085e10b92b5df314645dd1ec855d9313835cf92bd15ccd19515c4f4d0e5c09abb45bf075745b642e405b104e755ad971495abc8ed05ab1743c5a3189ca5a2a1e4759966aca58d9d41758afec9558804da1586cdc5d57506040573356b75710ed6656f6dacc56e4d51856c51a7055cccda355b56957559dd18c54faa4b654b7c9be
  | 8, 6 => 0x7761408c775fe21d77564bb97703944876e81b3a75c2415d75b4b9f875ae762f75a33844757c98e9757993917506df3b74c128e3748f851c744b2fc67433b9e773fe204f73f2d574739aba4d73691db572b85b117276fc04724cc6ed71ed8a39716e180b7159ccc0709f29e06ffad12e6fe334a96f96aa0c6e9f6f316def1a866ddf9bf86dde35bb6dc9ac696dbc2b046d3d86646ce1db266ccba2d86cc2687f6c3fb0cc6c2af9786c21c35c6bf320536bdfc9916b3ff81c6aad1ab56aa615616a2af34b69dfd862697b8d36696c7d4d68745794686b79bd6822534b67fd978d67f4ec4c67c3833566a00faf66963696668492776673a3f365a9e55465a3f96a
  | 8, 7 => 0x85d3a581858e4ab48552cf1785096e7584fa6da484be5e8384a3647c84a00716848e7339847d64f584554d6184515c6283f95bee83a757a58379858d82d9afe982912c538246e36e8245fc6c81b5bea881a96b4a80df7e4d80ce378f80bf2f2980808c4180761e008059a252803527297fecd8c47fdacc907fd0a08c7f4627427f3218677f07cb617eb1fcf27eb028c67e66cd0b7e439ce07e29b6107df89e587ddf8e827dc0c5337dbe67387ccce03f7c6652a27c0430ef7bf0e1537be06ce07bc5fc4b7b9742f07b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47a7d51517a72d5957a4a86af79eac4a4796de2c7796cd8a379413ee278a39994
  | 8, 8 => 0x971576b396ebd01496d0746a96bfd52d9684ea8295f6170295beaa36958dde639575775e9571fa2195152c9b9403e07a93ef512a9333131a92e0a5cc928f6a04925f47ca924c0e449222e770916cbbed9132947790bdf75290bb5efa9036465c90222cbd9016997d8f7e85b78f7e68f48f53e3b98eae66458eab66738e6174548e158a828dfc005e8d9ed34a8d8d8c8c8d7d2b808cf9d90f8c768b538c619a108c564a1f8b44b64e8b313f378af104c38abc432d8a59084f8a087668898adeb0891d8b73884ba88088476cd98836d176882cc92987d44ae6879fc4ff878f7c0086fa61e786ca8c49869920c38679d8ee8655e290863f0645863e8dca85e9baae
  | 8, 9 => 0xa8249728a7d6ccb2a7b45779a7a3524ca787170ba7325707a707e295a69ea38aa6132c8fa5b90342a5979a20a54897d8a4219285a4050625a2dc573ea23e0734a22ad984a2059931a1f93924a1af7b6ca1a54eb9a1532b36a129d3fda1227608a11191f4a0580e3aa02f27bea025d6c4a01ea369a011c4b79fe86e8d9fdffdca9fa8003b9f8059509f7083209f665d639efa078e9d99e6009d7dd3be9d70ba859d4346a79cbba7049b8539029b1796dd9b0997579af4a6149a74c3bf9a6fb1559a352d209a24df759a1ae87b99f3538199f209fd99e605dd99ceca7c99a889eb9980045f991d9b8b98a02c33988a940b983b62c4980b9786972a67f6971b78fa
  | 8, 10 => 0xb917cd8fb91526ddb8df237ab8c5c946b84fe4f7b7f3667ab7df36a2b7bcff6cb777c4cfb7304f88b6e81122b6b87180b6ad522db624cd16b5f3d32ab4a29fe5b398956eb38bd90ab36f1e86b359fd8cb2eae545b295fdaab2840b19b1fbc708b1c03c6db1089f3db0f6fe7bb0ba412eb09a4fd3b07988ffafe6373aafb0ccd5afa9f389af22ab5caedf1bd4ae7733f6ae54042aae4e48d9ae13f666adb40031ad50cfe1ad3efc7bad2b887fac905a35ac857047ac0707d9ac040c56ac03c689aba938e9ab8343f3ab623f55ab5143c1aac4f57aaaab0016aaa0bd87a9dcb0daa923d7a4a900583aa8f8ae34a8e4b8cba8d2b317a8c3cb96a8557bcba850758b
  | 8, 11 => 0xcd80cb62cd6f177acd12eb77cc774720cc72b8d1cb9ed109cb4cccc0caed98d6caa8a944ca5ab8dac95ae30ec926dd4dc8e4a6bbc894752ec88e04d1c87414b8c78ef939c78e6c5ac6d80480c6961c3bc647bb61c625c1e1c5abd254c577fa23c56e85b2c5390551c4c3a943c423cc4ac401c7bcc3c94e1ec397ce49c391feefc35c2706c31a71ffc2dfe1a9c2838668c1c961a3c0eaf466c098f01dc01f313fbffa6377bf8a0a7fbf043721beaa9bedbe91d0bebe91cc00be9151c1be46a967be3fcc75be3cff8dbe33af47be137c31bdadf2e6bd65de7abceb6dddbcb2b5c1bbaadb1ebb8e082bbaf17c84bac7e909ba7e2584ba6412eaba5dd02cb995bea1
  | 8, 12 => 0xdf424ec7df333469df3041e7def13f23deea97d0ded08536de410a85de3d5df5de2370f6de19c3cddd836026dd5f96a2dd2676c2dd1d346edd19f566dcdb46dbdcae7700db9cc1d4db78ca7cdb22e5a3dad51e53daa5403eda67c8b7da3e4308d9d7a6ccd9c165f0d980a4dad964576dd92f797bd8a058a1d83ae811d76bca8ad76b586dd7575791d744e4e4d726c598d7202886d70629ebd6d9413cd5bf3d22d5a17579d5785759d56e1b5dd5459bb7d5437129d4e71ac7d4cda1f0d46d5c29d4029aa7d3d4e951d3cc1155d3a2463fd3360f72d303e22ad3019eb3d2ef6187d2093797d0cad57cd0a04b2ccfece1f4cf7e006acf539ec1cf476480cf2bfc21
  | 8, 13 => 0xf1551f9cf14b4844f110d2ecf0c94cbff08bbb4af023cf4befe3c371efced22eef8f5aa1ef879622ef463ff4ef3b14b5eee74714edae4aefec2330c4ec02065ceb9a0147eb8f734beb6e52dfea7a878dea52f08fe9c11186e991ac6fe98d012ee98519f3e970ad47e95cc9d1e955a311e93f53c7e90c618ae8d4bc73e85b1d81e8509b6ce83dbd95e816f027e815afe5e80d3f34e7b46f4be646e807e615701ce6156434e5dfbd34e5b9d19ce5b3348ae5af2f94e5439b84e4f1973be4ee52bee48b24f7e47ff537e474394ae3bc4c74e39c45fae2b31bb3e290784ce2699555e1daa23be1c2d238e1b418c1e1693461e145aa89e0fe3836dfdbee33df752a01
  | 8, 14 => 0xfff93da4ff42f187ff3f1500ff27f417ff1600c5fe9a5094fe803dfafe1aa226fddd456efdcbb131fcfd74c7fc481500fbd7cab9fb8c9ad2fb7f6cb6fb443382fa3b72c5fa227f4ffa21c40afa15893bf9c60edff96765a9f9305a69f8df323ff89c7396f7f6f622f7705476f70383bcf6e436e7f6ba45b7f6434feef5fca222f5d284e5f59dd27af589f083f584cf2cf50052a3f4d53b27f4a87c20f4611a7ff3f7ad9df3b5d1abf2d80fa1f2510bcaf1d02b41f1b3c92ff1a19d78f194385df190e16c
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f1b3c92fddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2be137c31b777c4cfb398956eb2f317faac905a35aa83b7faa8e4b8cba68b9523a11191f49222e77085e9baae803527297be7163e7b9511f56bf320536aa6156163e0daa35c4f4d0e586cdc5d506e1bf94d8b8bdc4772ad2b475dbbe84328eb013f9c28ee3dd5d1c13d421e4436c21e23343d60ba30be63352efa42272eaf12402a92cbe415d59321120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0c0c000000000f000f000f000f000f000c000f000c000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff0000ffff0000ffff0000f0f0f0f000000000f0f0f0f000000000f000f000f000f000f000f000f000f000ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaa8888aaaa8888
  | 0, 1 => 0xf0f0a0a0f0f0a0a0f0f00000f0f0000055555555555555555555555555555555ffffaaaaffffaaaaffff0000ffff000033333333333333333333333333333333ffffffaa00000000ffffff0000000000ff00aa00ff00aa00ff000000ff000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fafaaaaafafaaaaaf0f00000f0f00000
  | 0, 2 => 0xf0f5f5f0f0f5f5f0f0fffff0f0fffffffffffff00000000ffffffff00000000ff00f000ff00f000ff00f000ff00f00000ff00ff00ff00ff00ff00ff00ff00fffffff0f000000000fffff0f000000000ffffaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaa0000aaaa0000ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 3 => 0xffffa8a8ffffa8a8ffff0000ffff0000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ffffaaaa00000000ffff000000000000ff00ff00ff00aa00ff00ff00ff000000ffffaaaaffffaaaaffff8888ffff8888ff00ff00f000f000ff00ff00f000f000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c80f0f0f0fffffffff0f0f0f0fffffffff
  | 0, 4 => 0xff00fa00ff00fa00ff00f000ff00f000f0f0f0f0f000a000f0f0f0f0f0000000fa00fa00fa00fa00fa00fa00fa00fa000fff0fff0fff0fff0fff0fff0fff0ffff0a0f0a0f000f000f0a0f0a0f000f000aaaaaaaaaaaaaaaa8888888888888888eeeeeeee00000000eeeeeeee0000000088888888888888888888888888888888
  | 0, 5 => 0xcccccccc00000000cccccccc00000000aaaaaaaa88888888aaaaaaaa8888888800005555000055550000ffff0000ffffffffaaaaf0f0a0a0ffff0000f0f00000f0f0e0e0f0f0a0a0f0f0c0c0f0f00000f0f0f0f0f0f0a0a0f0f0f0f0f0f00000fcfca8a8fcfca8a8fcfc0000fcfc0000ffffa0a0ffffa0a0ffff0000ffff0000
  | 0, 6 => 0xfff0fff000000000fff0fff000000000fffffafa00000000fffff0f000000000cccccccc88888888cccccccc88888888ffffffffffffffff0000000000000000f0f0f0a0f0f0f0a0f0f0f000f0f0f00000000000ffffffff00000000fffffffffff0aaa0fff0aaa0fff00000fff00000f0f0a0a0f0f0a0a0f0f08080f0f08080
  | 0, 7 => 0xfffffffff0f0f0f0fffffffff0f0f0f0fcfcfcfc00000000fcfcfcfc00000000aaaaaaaa00000000aaaaaaaa00000000fafafafa00000000fafafafa00000000ffffaaaaff00aa00ffff0000ff000000ff00ff0000000000ff00ff0000000000f0f0f0f0f000f000f0f0f0f0f000f000a8a8a8a8a8a8a8a8a8a88888a8a88888
  | 0, 8 => 0xcc33cc33cc33cc33cc33cc33cc33cc33ffffffffaaaaaaaacccccccc88888888f0f00000f0f00000f0f00000f0f00000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0aa88aa88aa88aa88aa88aa88aa88aa880000ffff0000ffff0000ffff0000ffffffffffffaaaaaaaa0000000000000000
  | 0, 9 => 0xcc00cc00cc00cc00cc00cc00cc00cc00ffffffffffffffffffff0000ffff0000ffffaaaaffaaaaaaffff0000ff000000c8c8c8c888888888c8c8c8c888888888ffa0ffa000000000ffa0ffa000000000fcfc0000fcfc0000fcfc0000fcfc0000fff0fff0ff00ff000000000000000000f0f0f0f0f0f0f0f0f0f00000f0f00000
  | 0, 10 => 0xffff0000f0f00000ffff0000f0f00000fffffffff0f0f0f00000000000000000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c00000000000000000fffffffffffffffff5f5f5f500000000f5f5f5f500000000ffffffffffffffffcccccccccccccccceeeeeeeeeeeeeeee0000000000000000ffccffccffccffccffccffccffccffcc
  | 0, 11 => 0xaaaaaaaaaaaaaaaa0000000000000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f800000000000000000000ffff0000ffffffffeeee00000000ffffcccc00000000f0f0f0f0f0f0f0f00000000000000000f888f888f888f888f888f888f888f888ffffffffccccccccffffffffccccccccf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 0, 12 => 0xffaaffaaffaaffaa0000000000000000ff00ff0000ff00ffff00ff0000ff00ff0f0f0f0f0f0f0f0f0f0f3f3f0f0f3f3f0ff00ff00ff00ff00ff00ff00ff00ff00000555500005555000055550000555555555555555555555555777755557777ffffffffaa00aa00ffffffffaa00aa00ffaa0000ffaa0000ffaa0000ffaa0000
  | 0, 13 => 0xfcfcfcfcfcfcfcfcfcfc0000fcfc0000ffffffffff00ff00ffffffffff00ff000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0000ff000000ffff0000ff0000000f0f0f0f0f0f0f0f0f0fffff0f0fffffffff0f0fffff0f0fffff0f0fffff0f0ff0f00000f0000000f0f00000f0000000fcfcfcfcfcfcfcfc0000000000000000
  | 0, 14 => 0xecececec00000000ecececec00000000ff0fff0fff0fff0fff0fff0fff0fff0f55aa55aa55aa55aa55aa55aa55aa55aaeeeeeeeeeeeeeeeeeeeecccceeeeccccffffffff00000000ffffff0000000000ff00ff00ff00ff00ff000000ff000000ffffffffffffffffc0c0c0c0c0c0c0c0ffff0000ffff0000f0f00000f0f00000
  | 0, 15 => 0xffaaaaaaffaaaaaaffaa0000ffaa0000aaaaa0a0aaaaa0a0aaaa0000aaaa0000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a500005555000055550000777700007777f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0fff0fff0fff0fff0fff00000fff00000aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8
  | 1, 0 => 0xa0a0a0a0a0a0a0a00000000000000000f8f8f8f800000000f8f8f8f800000000f800f800f800f800f800f800f800f800fcfcfcfcfcfcfcfccccccccccccccccc0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3faa55aa55aa55aa55aa55aa55aa55aa55ff00ff00ff000000ff00ff00ff000000ffff8888ffff8888ffff8888ffff8888
  | 1, 1 => 0xffaaffaa00000000ffaaffaa00000000ffffffffffffffff55555555555555550000000000000000aaaaaaaaaaaaaaaaffffafafffffafafffff0f0fffff0f0ffcccfcccfcccfcccfcccfcccfcccfcccc000c000c000c000c000c000c000c000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00f0f0f0f0fff0fff0f0f0f0f0fff0fff
  | 1, 2 => 0xaaaaa8a8aaaaa8a8aaaa8888aaaa8888c888c888c888c888c888c888c888c888faf0faf000000000faf0faf000000000ffffaaaafafaaaaaffff0000f0f00000ffffaaaaffffaaaa0000000000000000ffffffff0f0f0f0fffffffff0f0f0f0f05055555050555550f0fffff0f0ffffff0f0f0f0f0f0f0f0f0f05050f0f05050
  | 1, 3 => 0xffffffffff00ff000000000000000000ffaaffaaff00ff00ffaaffaaff00ff0055555555555555555555ffff5555ffffffffffff88888888ffffffff88888888fffcfffc00000000fffcfffc00000000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffffffaaaaaaaaffffffffaaaaaaaafff0fff0fff0fff0fff0fff0fff0fff0
  | 1, 4 => 0xf0a00000f0000000f0a00000f000000000000000000000003333333333333333fafa0000fafa0000fafa0000fafa0000ffffffffffffffffc000c000c000c000f00ff00ff00ff00ff00ff00ff00ff00fffffeeeeffffaaaaffffccccffff0000fc00fc00fc00fc00fc00fc00fc00fc00f0f0c0c0f0f00000f0f0c0c0f0f00000
  | 1, 5 => 0xfcfcfcfcfcfcfcfcfcfcccccfcfcccccf0a0f0a0f080f080f0a0f0a0f080f080ffffffff00000000ffffcccc00000000aaaaaaaa55555555aaaaaaaa55555555a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0cc88cc88cc88cc88cc88cc88cc88cc88aa00aa00aa00aa00aa00aa00aa00aa00fff0fff0fff0fff00000000000000000
  | 1, 6 => 0xffaaffaaffaaffaaffaaffaaffaaffaaff88ff88ff88ff88ff88ff88ff88ff88f0f0f0f0a000a000f0f0f0f0a000a000f0f0f0f0f0f0f0f0f0f0f000f0f0f000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0ffffaaaaffffaaaaffff8888ffff0000fff00000fff00000fff00000fff00000aaaa8888aaaa8888aaaa8888aaaa8888
  | 1, 7 => 0xffffffaaffffffaaffffff00ffffff00f0f0f0f0f000a000f0f0f0f0f000a000ffffaaffffffaaffffff0000ffff0000ffaa0000ff000000ffaa0000ff000000ff00ff00ff00ff00f000f000f000f0000f5f0f5f0fff0fff0f5f0f5f0fff0fffffffaaaaffffaaaaffff0a0affff0a0a33333333333333330000000000000000
  | 1, 8 => 0xffffffffffffffffffffccccffffccccfaaa0000faaa0000faaa0000faaa0000fffffffff0f0f0f0ffff0000f0f00000ffffeeeeffffeeeeffffccccffffcccccccc8888cccc8888cccc0000cccc0000ffffffffff00ff00ffff0000ff0000000000f0f00000f0f00000f0f00000f0f0ff00ee00ff00ee00ff00cc00ff00cc00
  | 1, 9 => 0xfafafafafafafafa0000000000000000ffffaaaaffffaaaaffff8080ffff8080f080f080f080f080f080f080f080f080fcf0fcf000000000fcf0fcf000000000ffffffffffff0000ffffffffffff0000e0e0e0e000000000e0e0e0e000000000fafaaaaafafaaaaaf8f88888f8f88888fefeaaaafefeaaaafcfc0000fcfc0000
  | 1, 10 => 0xfaf0faf0aa00aa00faf0faf0aa00aa00ffffffffffffaaaaffffffffffff0000ffffffffff00aa00ffffffffff000000ffffafafffffafafffff0000ffff0000f0f0f0f0f0f0f0f0c000c000c000c00000005050000050500000f0f00000f0f000f000f000f000f000f000f000f000f0f0f0f0f0f0f0f0f0f0f0c0c0f0f00000
  | 1, 11 => 0xffffffff00000000ffff000000000000ff00ff00ff00ff00ff00ff00ff000000fafafafafafafafafafafafafafafafafffff0f0fffff0f0fffff0f0fffff0f0ffffccccffff0000ffffccccffff000000000000f0f0f0f000000000f0f0f0f0f8f8f8f888888888f8f8f8f88888888857575757575757575757575757575757
  | 1, 12 => 0xfafaaaaafafaaaaafafa0000fafa0000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffffffffcccc8888ffffffffcccc0000ffffffffffffffff8888888888888888ffffffffffffffffcc00cc00cc00cc00f0f0f0f0f0f0f0f05050505050505050f0a0f0a000000000f0a0f0a000000000f0f0f0f0f000f0000000000000000000
  | 1, 13 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaa03030303ffffffff03030303ffffffffa8a8a8a8a8a8a8a80000000000000000ff00ff00ff00ff00ff00cc00ff00cc00ffaaffaaff00ff0000000000000000005a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5afff00000ff000000fff00000ff000000f0f0f0f080808080f0f0f0f080808080
  | 1, 14 => 0xf000fffffffff000f000fffffffffcccccccc33333333cccccccc33333333ff00ff00aa00aa00ff00ff00aa00aa0099999999999999999999999999999999ffff0000ffff0000fcfc0000fcfc0000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc00ff00ff0fff0fff00ff00ff0fff0ffffafafafaaaaaaaaa0000000000000000
  | 1, 15 => 0xffffffff00000000f0f0f0f000000000ffff0000f0000000ffff0000f0000000a0a0a0a0a0a0a0a0a0a00000a0a00000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeefffffffff000f00000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0c000f0f0c000f0a0f0a0f000f0000000000000000000
  | 2, 0 => 0xfffffafafffffafafffff0f0fffff0f0fffff0f0fffff0f00000000000000000faaafaaafaaafaaa0000000000000000ececececececececececececececececffffffff00000000fffff0f000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000aaaaaaaaaa00aa00aaaaaaaaaa00aa00ffffffff00000000eeeeeeee00000000
  | 2, 1 => 0xff00ff00ff00ff00ff00f000ff00f000ffffaaaaffffaaaaffff8800ffff8800eeeeeeeeeeeeeeeeccccccccccccccccfffaaaaafffaaaaafff00000fff00000ffffa0a0ffffa0a0ffff8080ffff8080ffffa8a8ffffa8a8ffff8888ffff8888ffffffff00000000cccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaa88888888
  | 2, 2 => 0xffffaa00ffffaa00ffffaa00ffffaa00ccffccff00000000ccffccff00000000f0f0f0f0f0f0f0f0c0c0c0c000000000ffffffffffffffff0f0f0f0f0f0f0f0ffcfcccccf0f00000fcfcccccf0f00000fffff0f0fffff0f0ffff0000ffff0000faaafaaafaaafaaafaaafaaafaaafaaaa000a000a000a000a000a000a000a000
  | 2, 3 => 0xdddddddddddddddddddddddddddddddd44444444444444444444444444444444aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8ffffffffffffffffffff0f0fffff0f0ffcfcfcfcccccccccfcfcfcfcccccccccf0f08080f0f08080f0f08080f0f0808003030303030303030303030303030303ffffffffffffffff5500550055005500
  | 2, 4 => 0xf500f500f500f500f500f500f500f500f0fff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f0f00000f0f0f0f0f0f00000ffffffff0a0a0a0affffffff0a0a0a0aaaaaaaaaaaaaaaaa8888888800000000fffffffff000f000fffffffff000f000f0f0f0f0f0f0f000f0f0f0f0f0f0f000ffffffffffffffffdddddddddddddddd
  | 2, 5 => 0x33333333333333333333000033330000ffff0000ffff00ffffff0000ffff00ff00ff0fff00ff0fff00ff0fff00ff0fffffff0505ffff0505ffff0505ffff0505cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffffffffffffffffffccccffff0000ff00ff0fff00ff0fff00ff0fff00ff0f
  | 2, 6 => 0x5050505050505050505050505050505ffff0000ffff0000fffff0f0fffff0f0f5f5f5f5f5f5f5f55555555555555555aaaaaaaaaa88aa88aaaaaaaaaa88aa88fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0f000f00000000000f000f000000000000000000000000000fffffffff0f0f0f0ffff0f0fffff0000ffff0f0fffff0000
  | 2, 7 => 0xffff0000ff000000ffff0000ff00ccccccccccccccccfcfcfcfcfcfcfcfc00007777000077770000777700007777ffffffffffffffffffff5555ffff5555ffffffffffffffffcccccccc00000000000000000000000033333333fffffffffffff0f0ffff0000fffff0f0ffff000000000000fcfcfcfc00000000fcfcfcfc
  | 2, 8 => 0xfaaafaaa00000000faaafaaa00000000fe00fe00fe00fe00fe00fe00fe00fe00eaeaeaeaeaeaeaeac0c0c0c0c0c0c0c0ccccccccddddddddccccccccddddddddffffffff0c0c0c0cffffffff0c0c0c0c000000000000000033ff33ff33ff33ff0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ffffff0f0fffff0f0ffffc0c0ffffc0c0
  | 2, 9 => 0xaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0af0fff0fff0fff0ff0000000000000000fafafafafafafafafafa0000fafa0000f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffffffffffffffff11111111111111110000000000000000fcfcfcfcfcfcfcfcffffffff11111111ffffffff1111111111111111111111111111111111111111
  | 2, 10 => 0x5ff05ff05ff05ff05ff05ff05ff05ffaaffaaffaaffaaff000000000000000000ff00f000ff00f000ff00f000ff00f0ff00fa00ff00fa00ff00fa00ff00fa000000ffaa0000ffaa0000ffaa0000ffaaffffffffffffffffaaaaaaaaaaaaaaaafaaafaaaf000f000faaafaaaf000f000fa00fa00f000f000fa00fa00f000f000
  | 2, 11 => 0xfcfc0000fcfc0000fcfc0000fcfcfffffcfcfffffcfcffffccccffffccccffff0f00ffff0f00ffff0f00ffff0f0000ff00ff00ff00ff0fff0fff0fff0ffff0f0f0f0f0f0f0f0f000f000f000f00007070707070707070707070707070707ffff0000ffff0f0fffff0000ffff0f0ff0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
  | 2, 12 => 0xfffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffcfcfcfcfcfcfcfcfff0aff0aff0aff0aff0aff0aff0aff0affffffffffffffff000f000f000f000feeeeeeeeeeeeeeeeeeee0000eeee0000ffffffffffffffff0f000f000f000f0000000f0f00000f0f0000ffff0000ffffffff3333ffff3333ffff0000ffff0000
  | 2, 13 => 0xffffffffffffffffeeeeeeeeeeeeeeee00000000000000003030303030303030ffffffffa000a000ffffffffa000a000fffffffffffffffff0f0c0c0f0f0c0c0ffffffffffffffffffffc0c0ffffc0c00000fafa0000fafa0000fafa0000fafaff00ff00ff00f000ff00ff00ff00f000ffffffff0f000f00ffffffff0f000f00
  | 2, 14 => 0xffffffff000f000fffffffff000f000ff5f5f5f5f5f5f5f5000000000000000000fc00fc00fc00fc00fc00fc00fc00fcff00ff00fc00fc00ff00ff00fc00fc00ffffffffffffffffffff8888ffff8888ffffffffffffffffffccffccffccffccff00ff00ff00ff00cc00cc00cc00cc0030303030303030303030303030303030
  | 2, 15 => 0xf0f00000f0f00000000000000000ffff0055ffff0055ffff0055ffff00550000000000000000ffffaaaaffffaaaafff0fff0ff00ff00fff0fff0ff00ff00ffffffffaa00aa000000000000000000ffffffff55555555ffffffff5555555555555555000000005555555500000000ffff0c0cffff0c0cffff0c0cffff0c0c
  | 3, 0 => 0xffff00ffffff00ffffff00ffffff00ffff55ff55ff55ff55ff55ff55ff55ff5555005500550055005500550055005500f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffff03030303ffffffff0303030300000000000000002222222222222222ffffffffff00aa00ffffffffff00aa00cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd
  | 3, 1 => 0xffffffffaaaaaaaa00000000fff0fff000000000fff0fff000000000000000000000aaaa0000aaaaf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ffffffffffffffffffffffff000000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a00000000000000007777777777777777f0f0f0f0f0f0f0f08080808080808080
  | 3, 2 => 0xf8f8f8f8f8f8f8f88888888888888888ffffffffffffffff0000000000ff00ffffffffffffffffff0a0a0a0a0a0a0a0affffffffffffffff0f0f0f0f00000000faf0faf0faf0faf0faf0faf0faf0faf00000000000000000ffaaffaaffaaffaaffffccccffffccccffffccccffffcccc00fa00fa00fa00fa00fa00fa00fa00fa
  | 3, 3 => 0xf0a00000f0a00000f0a00000f0a00000ff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0ffffffffffffffffff0505050505050505fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f00000fff00000fff00000fff00000fff00000ffff0000f0f00000ffff0000f0f003030303030303033333333333333333
  | 3, 4 => 0xa0a0a0a0a0a0a0a08080808080808080ff00aa00ff00aa00ff00aa00ff00aa00f0f0f0f0f0f0f0f0f0f0f0f0f000f000ffff0303ffff0303ffff0303ffff0303ff00ee00ff00ee00ff00ee00ff00ee00ffffffffaa88aa88ffffffffaa88aa88ffffffffffffffffffffcc00ffffcc00f0f0f0f0f0f0f0f0f0f0f0f000000000
  | 3, 5 => 0xcccccccccccccccceeeeeeeeeeeeeeee33223322332233223322332233223322afafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0accffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00cccccccccccccccccccccc0000cccc0000fffffffff0f0f0f0ccccccccc0c0c0c0
  | 3, 6 => 0xfffffffffffffffff0f0f0f000000000ffff0000ffff0000ffff0f0fffff0f0fffffffffffffffffffffffffffff0000ffffffffffffffffffffffffcccccccc000033330000ffff000033330000ffffffffffffffffffffff00cc00ff00cc00f8f8f8f8f8f8f8f80000000000000000ffffffff33003300ffffffff33003300
  | 3, 7 => 0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffffffffffffffffff00ff00ff00ff00ffffaaaaffff0000ffffaaaaffff0000ff00fc00ff00fc00ff00fc00ff00fc00f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e00f0f0f0f0f000f000f0f0f0f0f000f00fffff0f0fffff0f0ccccc0c0ccccc0c08f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f
  | 3, 8 => 0xffff0a0affff0a0affff0a0affff0a0affffffffffffffff5050505050505050ccccccccccccccccccccffffccccffffffffffffffffffff4444444444444444ffffffffffffffffffffaaaaffffaaaa000000000f0f0f0f000000000f0f0f0fafafafafafafafaf0f0f0f0f0f0f0f0f11111111111111113333333333333333
  | 3, 9 => 0xfffffffffffffffff000f000f000f00000330033003300330033003300330033fafafafafafafafac8c8c8c8c8c8c8c8ffaaffaaff88ff88ffaaffaaff88ff88aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8f8f80000f8f80000f8f80000f8f80000f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5ffffffffffffffff000000000f0f0f0f
  | 3, 10 => 0x333300003333f8f88888f8f88888f8f88888f8f8888832323232323232323232323232323232ffffffffffffffff555555550000000000ff00ff00f000f000ff00ff00f000f000000000ffffffff00000000f0f0f0f0f0fff0ff00000000f0fff0ff0000000000000000fafafafa00000000fafafafa
  | 3, 11 => 0xffff0000ffff0000f0f00000f0f0ffff000fffff000fffff000fffff000ffff0fff0fff0fff0ccc0ccc0ccc0ccc0ffffffffff00ff00cccccccccc00cc00ffffa0a0ffffa0a0ffffa0a0ffffa0a055ff55ff55ff55ff55ff55ff55ff55fffcfcfcfcf0f0f0f0cccccccc000000000000000055ff55ff0000000055ff55ff
  | 3, 12 => 0xeeeeeeeeaaaaaaaacccccccc0000000000000000555555550000000055555555fffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000ffff3333ffff3333afafafafafafafaf000000000000000000000000ffaaffaa00000000ffaaffaa0000000000000000fff0fff0fff0fff000770077007700770077007700770077
  | 3, 13 => 0xffffffffaaaaaaaaffff0000aaaa0000ffffff00ffffff00ffffff00ffffff00ffffffff05050505ffffffff05050505f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ff0fff0fff00ff00ff0fff0fff00ff00ffffaaaaffffaaaacccc8888cccc88880f000f000f000f000f000f000f000f005f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f
  | 3, 14 => 0xf000f000f000f000f000f000f000f00000000777777770000000077777777f0f0f000f0f0f000f0f0f000f0f0f000ffffffff00cc00ccffffffff00cc00ccffffffffffffffff00cc00cc00cc00ccffffffffffffffff00000000ccccccccf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffffffffffffffff0055005500550055
  | 3, 15 => 0xfafafafafafafafaffffffffffffffffaaaa8888aaaa8888ffffffffffffffff5f5f5f5f5f5f5f5ff0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00f0f0f0f000000000f0f0f0f00000000eeaaeeaaeeaaeeaacc00cc00cc00cc00f0a0f0a0f0a0f0a00000000000000000fafafafaaaaaaaaafafafafaaaaaaaaa
  | 4, 0 => 0xffffffffffffffff0000555500005555ff00ff00ff00aa00ff00ff00ff00aa00ffffffff00000000fcfcfcfc00000000ffffffff00000f0fffffffff00000f0fff00ff00ff00ff00ff0fff0fff0fff0fffffffffffffffff00000f0f00000f0f0055005500ff00ff0055005500ff00ff0000000000000000a0a0a0a0a0a0a0a0
  | 4, 1 => 0xffffffffffffffff0000000055555555ffff00ccffff00ccffff00ccffff00cc33333333222222223333333322222222ccddccddccddccddccddccddccddccddaaaaaaaaaaaaaaaa8080808080808080ffffffff00000000ffffffff0f0f0f0f50505050505050505050505050505050aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
  | 4, 2 => 0x33333333000000003333333300000000000000003f3f3f3f3f3f3f3f5555555555555555777777777777777700000000000000000000f0f00000f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0aaaaaaaaaaaaaaaa880088008800880054545454545454545454545454545454ffaaffaaffaaffaaffaa0000ffaa0000
  | 4, 3 => 0xff00ff00fa00fa00ff00ff00fa00fa00ffffffff00550055ffffffff00550055f0ff0000f0ff0000f0ff0000f0ff0000ff00ff00ff00ff00fa00fa00fa00fa000000000000ff00ff0000000000ff00ffababababababababababababababababf0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0f0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
  | 4, 4 => 0xffffffffffffffff0303030303030303f5f50000f5f50000f5f50000f5f50000ffffffffffffffff0c0c0c0c0c0c0c0c0000000000000000ffffffffff00ff00f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0fffff000fffff000fffff000fffff000ff0cff0cff0cff0cff0cff0cff0cff0c00000000eeeeeeee00000000eeeeeeee
  | 4, 5 => 0xffff0000ffff0000ffffaaaaffffaaaaaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a80055005500550055005500550055005503ff03ff03ff03ff03ff03ff03ff03ff88ff88ff88ff88ff88ff88ff88ff88ffff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000
  | 4, 6 => 0xfffffffffffffffffffff0f0fffff0f0aaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aaff00ff00ff0fff0fff00ff00ff0fff0fff03ff03ff03ff03ff03ff03ff03ff030000000000000000eeeeeeeeeeeeeeeefffffffffffffffffcfcfcfcfcfcfcfca8a8a8a8a8a8a8a88888888888888888
  | 4, 7 => 0xffffffffffffffffffffff00ffffff00f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fcf0fcf0fcf0fcf0cc00cc00cc00cc0000000000fffff0f000000000fffff0f0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0fc00fc00f000f000fc00fc00f000f0000000000000000000fffff0f0fffff0f0
  | 4, 8 => 0xffffffffeeeeeeeeffffffffeeeeeeeeeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeecceecceecceecceecceecceecceecc00003333000033330000333300003333ff05ff05ff05ff05ff05ff05ff05ff05aaffaaff00ff00ffaaffaaff00ff00ff00ff00ff00ff00ff00f000f000f000f0ffaaffaaffaaffaacc88cc88cc88cc88
  | 4, 9 => 0xffffffaaffffffaaffffffaaffffffaa00000000aaaaaaaa00000000aaaaaaaaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffffffffffffff00ff00ff00ff00ffffccffccff00ff00ffccffccff00ff0000000000000000005555555555555555fafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffcc
  | 4, 10 => 0xffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffeeff00ff00ff00ff00aa00aa00aa00aa0000000f0f00000f0f00000f0f00000f0faaaaaaaaaaaaaaaaaa00aa00aa00aa0000000000000000000f0f0f0f0f0f0f0faaaaaa00aaaaaa00aaaaaa00aaaaaa00ff00ff00ff00ff00ff00ff0000000000
  | 4, 11 => 0xfefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0000000000000ffff000000000000fffffffffffffffffffffafafafafafafafaffffffffffccffccffffffffffccffcc000000000000000000000000ffffffff22222222222222222222222222222222fffffffffff0fff0fffffffffff0fff0
  | 4, 12 => 0xff000000ff000000ff000000ffaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaaffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 4, 13 => 0xffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaffff5555ffff5555ffff5555ffff555533333333000000003333333300000000fffffcfcfffffcfcfffffcfcfffffcfc
  | 4, 14 => 0x33003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffff00ffffffffffffff00ffffc0c0ffffc0c0ffffc0c0ffffc0c0eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00
  | 4, 15 => 0xff00ff0000000000ff00ff00ffffeeeeffffeeeeffffeeeeffffeeeeaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffffcc00ffffcc00ffffcc00ffffcc00eeeeeeeecccccccceeeeeeeeccccccccffffffffffffffffaa00aa00aa00aa00000000000000000000ff00ff00ff00ffffffffffffffffffaaaaaaaa00000000
  | 5, 0 => 0xfffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0ffffffffffffffffa0a0a0a0a0a0a0a0ffccffccccccccccffccffccccccccccfffffffffcfcfcfcfffffffffcfcfcfc00000000cccccccc00000000ccccccccfffffffffffffffffff0fff0fff0fff0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
  | 5, 1 => 0xff00cc00ff00cc00ff00cc00ff00cc00aaaaaaaaaaaa0000aaaaaaaaaaaa0000fffffffffffff0f0fffffffffffff0f0ffffffffc0c0c0c0ffffffffc0c0c0c0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x341a00c010154160400f064055034020040506141000c010141750581503c0101540303c010141450400303c050314130400f00405500c0f0080101541200c020041150400303c0103940d00c020140c502c0a0240101540302002004055010070180101540400c02004005
  | 5, 0, 1 => 0x74100a8010154160a4020040550a0030080101541609c0f00405503410098010154160940f0040550340300405091416010230042250341002421081416008010141750580f0080503141607c020041e50741c0240101541003c0101418506c030080101541603c020040e5
  | 5, 0, 2 => 0x5830008010154360400f004055010230d4050d141000c0f0040550580a0cc010154160342300405503c02004050c94160c402004055034030080101541000c300040550580d0080107940d040090bc2e500c02004050b541603c010142450b01000c010154160402b004055
  | 5, 0, 3 => 0xd0f80200405503410024350f541603c020040550403c03c0101540d00c020040e50ec3a0240101540d0e83900405505804008010e140d0dc02004055
  | 6, 0, 0 => 0x10030084c0143460104b008010143460584a00801078346010030080101449601003120020040560580402447014346010030080101422601010024011183d605810114440140c60400900c010142d60580410c011083460e83900405104346010030080101440603410024010383260fc0d040030040560580d040090042e6
  | 6, 0, 1 => 0x1640d040090bc0560584e1600200405615c1000c01014566058040405500405615004068030040560105300801014346010030040e09034600c450085200405603409008010143260341000c0f00405601010024210805160580d1400913c056128030080101434605845004440141460584e010020041e60584d04009004056
  | 6, 0, 2 => 0x1003120010141461840d040090040560103e004050903460580d040090041e6040090200101432600c020040e104346180030080101434605804008010785f6010100242f0b85f60580d0405e00405601003008010145d60101000c480140c601010024010003261700d0400900405601003004050905b60105a00c01014346
  | 6, 0, 3 => 0xf802004051043460103e0080101468601003008010146760106602401014346058040400101465603409004050503260581b04009004006058310400900405600c02004051045b6034100240503032605804004051903460341002403004056058280240200405605810024010446360584508c010143460580404009004626
  | 6, 0, 4 => 0x5804008010783460400903c010143260582c04009004056058040404806405600c7000801014346058041bc020040561b80d0e8090040560581b040010146d61b0030080101434605804008010146b60d80d0400900405604810024010443260586a04048004056010030140c09034600c69008010143460584e01023004056
  | 6, 0, 5 => 0x58041e4020040560dc450080101434605804008011e0346010021dc010143460580d1d8090040560101000c5500405605804024011d434605804040091d02061cc041c8090040560403c114010145b6010030080101434605804120020040e601003008011c40560580408c010145f605810024010382d600c020140c104346
  | 6, 0, 6 => 0x10810e401014346010101200101418605880040090041160587f040090040560e839114010143460580d0700900405605812040090047e60584a008010145b60100300852004056058040087d08034615c1a00c0101434605804040011f034605810024010147b6058040407a00405605809008010142d605804008520041e6
  | 6, 0, 7 => 0x5809004050502d60100300801110056058101148907834605804120020140c60103a00405220346138040e83900405605810024050302d61500400c0101424601003008010148760580d040090040e6010862140101434604003114840040560581011401014836138040dc020040560580d03c020040560580402401208346
  | 6, 0, 8 => 0x1003008010148e60580404009004386058101288907834600c45008010383460341000c0200405601003008010148d601001014240603460588c0400900405615003008010144160580d0240200405603437040090040560108b00c8a01434604003114010385b6034100f009004056058100243000405601037008010145f6
  | 6, 0, 9 => 0x801014181043460101a00c0101456605894040090040560481000c4800405600c45008010145b6010030080101411601010024350f4406010030080101493606c10024010143262480d0400900405605810024010149160103a0e4010145f605804040900040560108f0e4010143460580408c520040560100300801078346
  | 6, 0, 10 => 0x2700d040090040560109b008010143460580d0240101414601010268010143462640408c010143460580d260020040560e8391a40101434605804040550040e6058040400900497601003008960143460f8450080101434601053008010383460580d040090140c61380400c020040e605804040430042260109500801014346
  | 6, 0, 11 => 0x580427809004226058100240f00405601010024350f45f600c45004050505b60108f04009004226058041540200405605812040090049d600c450080503034603410024030040e6068030040510434601003008010385f6138040f80200405604003114050305b60f84a008010143461b03a0e4010143460581003c01224056
  | 6, 0, 12 => 0x5845008840040560100300801014a662940300801014346034100f809004056010030080129005605804094480040560580428c01014346058a20400900405604c0d040090040561380400c020140c60340900c020040560103e008010145f60580428489078346010370085200405605810280010145b601003008010149f6
  | 6, 0, 13 => 0x101015407004056010030080103834601003008050305f60580d040090d40560400900c08004056058041540101414605810114190145b601010024012b03460101002403004006040031140101456605804008012ac2260580410caa2a43460584500801014a8605804040550140c60103a0e4520040560582329c01014346
  | 6, 0, 14 => 0x15003114020040562640d040090043d6058b204009004056010100242100422604003114010146862c4030080101434605804168012ac3460580d04009004b060580d05409004056058042bc020040560340900c01014146058042b80101434605804008010785b605845008010385b62b4040405500405603410024030140c6
  | 6, 0, 15 => 0x103e008520040560580d2dc09004a96058040081e03034611402004050603460580d2d8090040560400900c0f00405604045004050605b605804094192ac346040b511401014346058041c8b400405605810114012cc056058121200200405603410004051b43260100300801014516048100240300411601003008520040e6
  | 6, 1, 0 => 0xc010142410434613804008010141860580d024020040e6010102f801014346058bd0240101414605845008050305b6058bc08c0101434605860040090042260581b0400900405601003008050303460580408c010383460580d0400906405605804120bb00405605804004052e8346058b9040010146d60100300801014b86
  | 6, 1, 1 => 0x580d0407a00405605810024080040e6010c504003004056058c40400930c05604045004440143260580d00c02004056010c20e8090040560581003c02004056068031140101434605804040900040e601003008520140c600c02004053043460580d3000900405601003008012380e6058bf028090040560580408c010145b6
  | 6, 1, 2 => 0x32c0408c0101434601002328010143460580d0240103814605810324090040560580408c050303460580402402004006058103200900405613804068030040560103e0080107834631c0400c02004056318030080101434603410024010141860580d040090380c60580d0402a0040560103a0e4010149f601002004050605f6
  | 6, 1, 3 => 0x1037008010145b60100300801014cf6058ce04009004056058b1008010145b605810004051b42d605804120010142460101a00c010145f601003008350143460484e00c0200405615016010020041e60580d024020140c6010370080103834620003008010143460100333401014346010cc008010143460580902002004056
  | 6, 1, 4 => 0x5812024020041160580409401078346058101140134c05605810114192ac34605810024080140c60581002401014d260580d02401014d160580d04039004056058450080101468605804040d000405606c100240300405605804040090000c60dcb10080101434605812040550040560103a0e401038346058100240f0040e6
  | 6, 1, 5 => 0x58040080136034605825114010145b60580903c020040560584a00801014686010d7008010143460580d0400900400605809020010141460581000c0f0040560103a0e4010145b63581d0400900405601002004050603463540d0400900405601086008010143460580402401000146058d4040010146d60581011484224056
  | 6, 1, 6 => 0x100300801014e06010df378090040560581f040090041e61a803008010143460100214801014186010370080503034605828040dd004ab6058dc0400f00405636c100e4010143460100300801014a860341002401014da60100300884004056010d9008010143460340400c020040560580d024050301462b40404009004006
  | 6, 1, 7 => 0x10030080138c0560581011401014e260103a0e405030346058100240f0140c605812024010441460100300819014346010e10080101434605804008962ac346010100e4350143460582800801014ab6058040088907834605804040af22405615016010230040560583b040090040560580d040010146d605812040090440c6
  | 6, 1, 8 => 0x5804040e60143463940d040090040560103e008010145b60580d0940900405601010024210805f615c1000c010145b60580404055004006058103740f00405605810024010141760101a00c520040560100300801014e460103e0080103834600c450040509034605880040090040060580903c0101414601003008010385b6
  | 6, 1, 9 => 0x580408c01014eb601048008010143261840410c010143460580d0403300405604009004050b4326058101140111005605804040013a83460581b040090040e60101000c0f004056010030080e0303460580d040430040563a4030080101434615c03008010143461380400c01014246010e8008010143460581039c09004056
  | 6, 1, 10 => 0x341000c010146d60103e008050303460100300801014f06010ef0e4010143460581b02402004056058101280111005605804154060040560580d0680900405601003004050905f60000d00c0200405501002004053b834601003008050305b6150040dc020040560580400801078ed628403114010143462b4043b009004056
  | 6, 1, 11 => 0x58b100801014a860341002401014326058101147d080346010f50e4010143460100300805030b860108500c0101434605804214010783460580d040092a805605804040093d03460580d2780900405600c02004051045f6058103cc011100560580d3c8020040560348f04009004056150040e83900405601003004053c4346
  | 6, 1, 12 => 0x58b904009004056010fa00c020040560580d00801014ab6058040041e0903460581b0240101414605804040f9004056058043b0550040560580408c01014f8601002004053dc346010030080101456605812040090040060580d040dd004ab60103700801014a860581b040090140c60580d09c0900405601010024f6014346
  | 6, 1, 13 => 0x3f80300801014346058101c0011100560580d1d8010146d6058020041e1043460580400801014fd605804008010786860001000c0f0040550580d040093f020604003114011100560109e0243501434605845004050905b60103a0e401014e060100300801014fb601003004050903461500400c020040e60400311401014876
  | 6, 1, 14 => 0x10df041020040560580d040010386d6010100243540434600c02148010144160580403c020040560101002500004226010103fc48004056010101540101432601002004050605b6010b50080101434604003114010783460341002421004056150040f8020040560100314801014246010020040e0603460100300801014686
  | 6, 1, 15 => 0x10100f048004056010020140c06034605823004051043460588c040010146d61381000c580040560101a00c010145b60580d008010146d601003008010150660580d02401014246010030080101505605804009040803460581011401038e261b03a024010149f640c04040480040560101a00c010383461500400c020140c6
  | 6, 2, 0 => 0x1003008aa0143460590e04009004056010030090d00405600c45008010145f6058100a40900405605810294192ac34605810020010146d602c0d040090040560590c040090040560a0100240300405605804040010006d62480d040010146d60590b040090040560590a040090040560101002401425086059070400f004056
  | 6, 2, 1 => 0x1603c02004055058450080111005605812040010446d60580d040f2224056058db040d00040560580443c480040560101000c010146b60103700405090346058450080101487611402004050c85b60580d004051b41460101a00c050303460580d2840900405605810114011100e6010020041e0c83460580d040050306d6
  | 6, 2, 2 => 0x150040080101418605810114014540560584500801078346058043b00900400601003008fc080346010030080101514605804008192ac3461641044c090143460101000c480040e60581003c010146d60dc02004051043464480400c020040560111100c01440346
  | 7, 0, 0 => 0x100900c020040e0d1c16138040404300405715016040a502401015c920100900405050347010092ec01014320d1c160101002401039187059171381002401015c1606809114010143470101000c01015141b5c1631c04040090040e70000311402004050d181601009008520140c70580900801014c10d1c61010b7024010143470100945801014140d1c040400900c010385b7
  | 7, 0, 1 => 0x591c0101002401015c161b010004051b43470580404009004000d1c040400900c01014e47058043141002401015c1000c45004051b43470105000c02004050d1c16138043b0090040570580446c02004050d1c16040a502401014cf701002004052ac320d1c1604009468010143471cc4e0101002401015c040403e024010383470580400801015190d1c130101002401038347
  | 7, 0, 2 => 0x58040403914801015c16010090140c05034705804094090040517dc16048100240101411705804260020140c0d1c163c8450080101434705880040090040e0d1c16010a1004051b4347058040400947d1e0d1c8f04009114010143470580402401014142e1c160400900405104677058db040090040e0d1d120101002401014327058040400914801475c92040010146d104347
  | 7, 0, 3 => 0x584e0101a02401015c04040093f0200c83470101017886004050d1c040403e024010145b70101002401015140c9c1604009114aa014347058c70100900801015c001380400c020040560589e02445004050d1c16318090080101434704c04040090040516dc16040091150d004057058040400948001039c0402403008010145b7058101c0010146d0d1c160100914801014d17
  | 7, 0, 4 => 0x5804040430040517dc040f809008010143470581002405030c10d1c1636c10024010145b715c1002403004050d1c041d8010146d0c834705804040092380e031c160341d0400900405704c0402402004050d1c160101002435038347058100140c1b4410d1c04040093a0010143470586004043004050d1c160484e040090040e70101002401014da0d1c160101048401014347
  | 7, 0, 5 => 0x58db02402004050d1c040400900c0e030347010100240101432101d220101000c01014347058040400914801001c160105800801014347058f212802004050d1c160101002401038cf71380404003004051b5c000580404055004056058a102401014410d1c1620010024010145b705804040011c4051b5c16010a1024010146872700402401014140d1ce90400900c01014347
  | 7, 0, 6 => 0x101002448004050c9c16034100240130c05705804024520140c051c1602401014143043470101002401014220c9ccb0580d040090040570586a1d809004050d1c16040dd114012ac3473700400c02004050d1c1603410024010143d705804024012380e051c16138043c8020040570588002402004050d1c16004051b41410434705804024cd004050d1c4e0108f04009004057
  | 7, 0, 7 => 0x5804024020d4050d1c99010100e40101434705804040f2224051a1c040400914801014da70000400c020040517d8160484e0240200405705810024011c405105c160101002401078ed7150040403c02401015c54058b1040090040570100900c01038140d1c16024452ec010143470584e01010024aa015c1613804278090040570fc040400300405159c1601010024350145b7
  | 7, 0, 8 => 0x150040400300801015c1631c04040090140c70000d0400900c010158040403c02401014cf70404a02401014320d1c1611402004052ac34701010024030140c16dc160101010c010146770581204009004110d1c1601010494010145b749004040010146d0d1c160101a024010145f7058103c889014410d1c54010370400900405705804040090040548dc160101502401038347
  | 7, 0, 9 => 0x100900c010141416dc04040010386d0c83470581029409064050d1c1601076004054506d7010100f8090140c0d1c040400900c01014f0723c6004009004050d1c0404003004051b45f704c04040090140c0d1c040240300805030347058040dc02004050d1c1601125008010143470400911452004050c9c1601126004053443470580404052004051b5c160100900801014cf7
  | 7, 0, 10 => 0x584e010092ec01015c164a4040400900405705860040092a8050d1c1604009114fc080347058040400921001039c160112802401014347058100244500405451c54248040400900405705804054090040516dc160112702401038347058043c8020040517dc1631c04024010141470580d0101002401039c0423c10024010145f70581b0400900405089c1613804040dd004ab7
  | 7, 0, 11 => 0x584e01002004052adc1601025024010143470586a040090040e0d1c164b010024010143470103e02401014140d1c161d845004051b434726404040090043d16dc16010104ac054a834705804040092a80517dc0400c0200405038347058040400900411081c160109e024010145f70580404102004050d1c1301009004050503470580d040f202401015c160101002401038a87
  | 7, 0, 12 => 0x40090040e104320d1c1636c090040505034726404024020043d0d1c3f0400300405104347058100244500405101c6004009004050c83470101000801014180d1c04040010146d0c85b70100900c01014d10d1c040403900c0101434731cad0101002401015c16010b60240103834701010024fc084200d1c1002403004051045f705804024010152d0d1c040400900405174327
  | 7, 0, 13 => 0x5804040090640e0d1c040400900c05030b870400911421004050d1c04008010146d0c8347058100244500405089c0423c100240101467701010024350143d0d1c0437403008010143474c4160101002401015c164c010004051b434705804040090140c4bdc162000900405050347058041404f0146d0d1c164b810024010143470100900405090320d1c160484e040090140c7
  | 7, 0, 14 => 0x111b00c02004050d1c160113300801014347150160109800801015c160484e024010141470584e01010024fc081d22010094c801014347058040240221001015c161a810024010145b70580404001110051b5c16010100240138c0e705804040dd004ab17dc162c41002401014a870580d04009004050b5c160101002405030cf70580404043004050d1c160340402402004057
  | 7, 0, 15 => 0x58500244f014410d1c1601025024520040570586a02402004050d1c16010b7024012a45b70580404001039141b5c1601010024014d40e704009004051043216dc16138041d8010146d71509c0101002401015c1601010024014d0347058042d8090040516dc16010090d40505034705804040092a80519dc16010ec024010143470580402402004052a1c040dc1002401014a87
  | 7, 1, 0 => 0x580d04009004052adc164d804040090040570000400c02004050d18540581002401014c1705804054090140c0d1c1601010004052346d701010024010143219dc1601010024190145b70240200405104320d1c5405810004051b44170100900c05030140d1c1601002004052ac5f7164040402f0146d0d1c160100900405050cf700016010020041e0d18040400900c01014567
  | 7, 1, 1 => 0x1b8040e839004050d1c16010090081901434705810024450053b015c16010100041e1b43470580404009004054e9c1601010004052386d7138040400908401015c04040093e8030040570580406809004050d1d3901003008010143470101002401015380d1c1601010024013900e7058100240111005105c1601010004ab4dc34705810114010386d0d1c040403c02419014347
  | 7, 1, 2 => 0x101000c010146d0d1c16010ec0245200405718404040010146d0d1c040401a00c010143470580402402004e3015c921a81002401014347059400101002401015c1604009004054fc34700016114020040516d816010104f80900405705810024010153d0d1c160101010c52004057150040400900c01039c99010100243d0303470593c0101002401039c164706a040010146d7
  | 7, 1, 3 => 0x58040400900405509c160405e004051043470580404001014111b5c160400900405234417058043081002401015c16010020040534434705804040010146d24dc1601002004054506d70580d0101002405031c1601003008010383471b01002401014320d1c1601010024fc0805f7010100140c1b4320d1c1601009008010385b70580404001015410d1c59040090bc05104347
  | 7, 1, 4 => 0x10b700c02004050d1c1002470004050c83470580404009004053f5c1601010024010786870580911401014240d1c160101002405030a87058040400900545015c1641c0d0400900405705810114010146d16dc0428409004050c8347058043c802004050d1c99010090043d0503470580404009510050d1d4301010004051b4347058040400921005031c1601076004051b45f7
  | 7, 1, 5 => 0x580404009081480d1c040400900c01014687058040680914801015c610400900405104347058040240200405391c1603404024010141470584e010100040e1b5c1611402004051b43470000400c021480101580451c09008010143470586a040090140c0d1c04004051b4140c83470580451809004050d1c16040090041e10434705810024010148e105c1615c1002401038347
  | 7, 1, 6 => 0x150040403e02401015c3f0101a00c01014347058042dc092a40c0d1c0404009084010145f70580402401014142a1c16010100e4010149f72480404001015141b5c5404c04040090040570580400c020040516dc1631c0404055004057040090140c104320d1c540100900c020040575240404009004050d1c04040090040e060347058040248400405051c160109800801014a87
  | 7, 1, 7 => 0x580404009004b3015c1601010024010154b7150162001002401015c0900405050410c834724810114010146d0d1c160404a024010145f70108f0400914801015c160103e008010143471501636c1002401015c1615c10024010145b7010103c889014320d1c0404003148010146d70586a02401014140d1c160101052809004057058091c0bb004050d1c040400900471014327
  | 7, 1, 8 => 0x58040414d02401015c1601009064050503470584e01002004051b5c160109e024520040570580404005031141b5c000580d040090040e601010024010141816dc6e0103a004051b43470585702402004050d1c16010100240e0305b7058040414c004050d1c16138040240101424705810024450040519dc1601010374012ac34701010024b5004050d1c16010f200852004057
  | 7, 1, 9 => 0x5810114050306d0d1c16010090040e0505b70001601023004050d181601002004052ac3470102502403004050d1c16011500240101434704c0405409004050d1c1601010024010154f70400900c5200405105c5405804040090d40570100900801014180d1c1601009004050514e7058040400903c01015c1601009004e301414705804040010386d17dc16010090080e030347
  | 7, 1, 10 => 0x5804024020140c16dc040400310c0101434705804040dd148012adc160108b0244f014347058040404800489015c9213804040010146d7058a102445004050d1c6e0e809004051043470581002401015530d1c5401010024030140c7058040400900552045c0404009148010143270580454409004050d1c1606c10024010143470580444402004ab0d1c1601001015141b4147
  | 7, 1, 11 => 0x58040240101414559c1601009004055543470580404009410200d1c16010090040e34434705804040390040e0d1c1601009004050905f705804040010146d27dc160101022405464347058040400900405451c16010090040539014700016034090080101581601154024010143470580400c020140c0d1c16040090040e1045f705845004051b4140d1c1618010024010145f7
  | 7, 1, 12 => 0x580d04009004051b5c990109e024010143470581056045004050d1c16010100240e030b870580400852004052adc1604009114011c4057010100240300405419c1615c1002405030347150160101502401015c1601076004051b434705804008010146d17dc16010024ac010143470580402401015570d1c540100900c0101414705804024bb14801015ccb0100300801014347
  | 7, 1, 13 => 0x101a02403004050d1c1601009004053445b705810024010144127dc16010100e4010145b7000160101002401001816138042840900405705810294010146d0d1c041400913c050c83470101002405030180d1c1601009004053c43470581b0400914801015c5426404040090043d726404040090d43d0d1c16128a102401014347058103c845224050d1c1613804040050306d7
  | 7, 1, 14 => 0x587602401014410d1c00058100240800405605809008010144117dc1613804004051b414705804040090040e159c160404556c0101434724804040010146d17dc160101000405568347010103fc010146d0d1c16180100240101467715004040010146d0c9c1601010374012ac8770580404001014a61b5c165641002401014347058040400900405089c1615c0900405050347
  | 7, 1, 15 => 0x580400801014ab21dc160108502401014347058103c84a224050d1c1601076148010146d70580d0400900405081c1658004040090140c7058101147d004050d1c16040090040557c3470100900405060140d1c165780404009004057058043c8020041e0d1c16010090380c0503470101002401110050c9c1601039008010143470595d040010146d0d1c160100900405570347
  | 7, 2, 0 => 0x40093fc01014410d1c16010100140c1b45f7058c70481002401015c1002403114010145f71501002401014410c9c1601010024010156270581002401014a6105c1601010024010156170584e010103c889015c54058042d809004057010f200c02004050d1c160100900805030b8705804040093e801039c04040090040e3683470001603410024050318540586a04009004057
  | 7, 2, 1 => 0x150160101002419015c04040090041e0c834701010024010148e0c9c040400908452004057000160340900405051816010a1024010145f705804024050301416dc10024450040e0c83470fc1000c45004050d1c16010100040e1b434701010024032a8050d1c161b010024010145f70101017801014320d1c54058042dc09004a9701010024010148d0c9c040400900d0d004057
  | 7, 2, 2 => 0x58101280914801015c1601169024010143475a004040010146d0d1c000103700801014346058040416712001015c16010100256600405705804594010146d0d1c16010100240101564705804040090640533dc99010100240140434705804004051b41417dc0404009004053685b7058040400958c01015c1601009008010145670584e010102d001015c1601043004052a4347
  | 7, 2, 3 => 0x160481002401045804040dd00c012ac347058a509409004050d1c16040091140101487704009114010143216dc16010090140c3443470596b0101002401015c16010100e40503034705804040090040e1a1c16010093e8020040570101002401014110c9c04024020040536834705810024010156a0d1c16040090140c1045f701010024010143224dc16010b702401108347
  | 7, 2, 4 => 0x5804008010146d0d1c04024032ec0101434701037040010146d0d1c16010100256f0042270580404009004055b9c1603410024fc0040575b40404009004050d1c16010103c8890145f705804040095b001015c160100900801014fb7010100f0010146d0d1c162c410004051b4347058500244513c050d1ccb010100e4010143470580402401014240d1c5405804024020040e7
  | 7, 2, 5 => 0x160400903c0101580400c02004052ac34705804040010146d145c160400911401110057058045c80900571015c1601002004055c0347058040e401014140d1c6a040010146d0c834705809004050504117dd22010030080101434705804040520040e1b5c04040030040509034713804040090040e0c9c0911402004050c83471501604045004051b5c3f1380404003004057
  | 7, 2, 6 => 0xdc1002401014410d1c9201010004051b43470580402402004051a1c163f8090080101434716410024450bc050d1c1601010024050305670403c02401014410d1c16010090140c050b87150160100300801015d12010100240300405705804040090040e5d9c1601009004055d4347058103cc0914801015c160117402401014347000040e839004050d18165cc0404009004057
  | 7, 2, 7 => 0x400300801014410d1c16040090040510451701010024033f0200d1c590580d040090040570580404009004d3015c040400900c010151470580404009064ab0d1c1606c04040090040571501615c1002401015c16138041400913c057058040245200405091c160405e11401014347058100244500405235c16010250240103834705810024520040e105c161801002452004057
  | 7, 2, 8 => 0xfc04040030040517dc041d803004051b434715016010100240e031c1601010024010b85f70581204009004b00d1c1601009004050505675e80404009005790d1c160400911401078347058100244500405239c165e010004051b43470580400852004051b5c1601010024fa0140c71380402402004050c9d770101002401014347058040400921089015c04040090140c368347
  | 7, 2, 9 => 0x5804094090040516dc040240101414368347010100240300405101c9204009004051043470400911405030320d1c1604009004053057f705804040050306d0d1c160101010c010383470597e04009004050d1c165f40404009004057058045f002004050d1c6101010024010157b71841002445004050d1c1601010004051b4b87150040400900405061c04040090040e0c85f7
  | 7, 2, 10 => 0x6040404009004050d1c1602402148010144172480404052004051b5c160480d04009004057010100240300405089c160105e214010143470103c09409004050d1c5913804040090bc05715016010090040e051c16010f2284890143470580428409004050d1c161a810004054506d70580404009600050d1c16010980040509034705804024fa00405051c160101002401420347
  | 7, 2, 11 => 0x580404009004051f9c040400900c4c014347058041400913c0517dc0404009004050c89f70103900c02004050d1c160400900405104b8727004040010146d0d1c1601010024010158270244500405050320d1c1603410024010140c705810128090041e0d1c16010010146d0503470584e0101017801015c160101002401039067010100240300405125c040400900c48004057
  | 7, 2, 12 => 0x580410c02004050d1c16310040400900405705804040012380e1b5c16010024100101434705804068090040e0d1c6113804040090040570107602401014320d1c0402402004050c85f70404a02403004050d1c000100300801038346058040400943405081c5405804024020140c7058bf0341002401015c1613804040090041e705804040430040516dc160101002405030687
  | 7, 2, 13 => 0x58042840914801015c04040030040e1b4347040a502401014320d1c4e0101000c48004057058040400914801421c1601009004050506870589800801014410d1c1601186024016143470580404184004050d1c161b01002452004057058c70101002401001c1601010148050306d713804040090140c0c9c10024031145200405705810004051b4c10d1d830101002401014347
  | 7, 2, 14 => 0x58043c8020040e0d1c16010100240101589705810374a5004ab0d1c0001003008010145b61b80420409004050d1c16010102d0010143470108f040090040e0d1c16010090080101506716404040090bc0517dc16040091c0520040571b83a02445004050d1c040400900405298327058040240200405415c160101002401015887059871381002401015c9c0400900405104347
  | 7, 2, 15 => 0x5810024520140c105d240101002401014347058040400900446015c16010100250d0040e705810024450040e17dc161a84e040010146d705810024012380e105c16138100245800405705804040010158a0d1c540580402401014d17058040405e0040517dc54058040403900405705804068090040516dc160101002401014e2705804148010146d051c4e0100900405050327
  | 7, 3, 0 => 0x100900c01014240d1c6e0580410c01014347058040418c004050d1c16278bc0240101434718404040090040517dd8b01003008010143470400900c01038410d1c04024ff2ec010143471801002403004050d1c0404003004051b45b7000040f802004050d181601010024010785f705804040092a80e0d1c160102502405030347010100240300405175c160109e02401038347
  | 7, 3, 1 => 0x1b84e0103a02401015c040403e004051b434705804040430140c0d1c04040090040e0c834704c04040010146d0d1c160107602401015147058091480101414105c0400c02004051b4347058040404800801015c16010f2008010145b701010024050303217dc0423c10024010145b763c160101002401015c040400900405638347058040400900405635c1631c04040010146d7
  | 7, 3, 2 => 0x5804024022a8050d1c16010100240503106705880040010146d0d1c16010090090d0040570587602445004050d1c1602445008010145f70400900c010144116dc1636c10004051b434701009004050503217dc166440d0400900405715016010090140c051c16010090040564034705804040092a80516dc1604009114010149f705804278090040516dc0423c0900801014347
  | 7, 3, 3 => 0x5804068090140c0d1c000581b040090040560581213810004051b5c0001003008050303462c41002401014320d1c100f8090040510434705804008012ac0e0d1c0400c0200405080347010100f809004051a1c040400900c010146770240300801014410d1c160119204009004057150040400900405369c16010430040505034705804024bb0040e0d1c161a810004051b45f7
  | 7, 3, 4 => 0x58040400900444015c1601010004051b595705804040010146d651c04040dd0f0012ac347040093fc45004050d1c0404009148010383270fc040400314801015c160404500444014347058040240101414419c540400911401014327059120101002401039c0402402004050c8347058100244500405299c1601010374012ac5b70580464c02004050d1c16010100d4051b4347
  | 7, 3, 5 => 0x5810024010159a0d1c1604009004056643471b01002403004050d1c1601010024010146b7058040400900405661c04040030140c1b43470580414043004050d1c1601010024010159770101002421014200d1c16010dd008012ac34705804284090041e0d1c045f003008010143471b8040e8090040517dc16010100240101596705804040010146d33dc0404009004050c8517
  | 7, 3, 6 => 0x59a10101002401015c16010101bc09004057010a102403004050d1c16041a0114010143470581010d9f004050d1c0400c020048a0143470108f040090140c0d1c1604045004890145b70580467809004050d1c1601010674010143470580400801014ab16dc1601010024010159c705804040090040e451c160119b00801014347058040403900405381c16138041d809004057
  | 7, 3, 7 => 0x5804040090040e101c1601015004051b434705810024010144133dc164a4db040090040570580444409005100d1c160109e0240503034701003004051b4140d1c16010100250d0140c705810024450140c17dc1604113024010143470580468c09004050d1c16040090d4051043470400900c70004050d1c16010760040e1b4347058043c8020140c0d1da20101002401014347
  | 7, 3, 8 => 0x1003008fc004050d1c0404009004050c8b8705804040093f02016dc1601010694010143470591c1a81002401015c10024030140c10434705804040f22241e0d1c4e01010024ff004057058101145200444015c1601010024010783470100900852004050c9c0423c0900405050347058040400900405239c16448040240200405732c0427809004050d1c166901002401014347
  | 7, 3, 9 => 0x58040240200405451c1601076004051b45b705804024aa014140d1c04040090140c0c8347010103c803224050d1c9901010024010b8347058c7010ec02401015c16010b70e401014347058040400912001039c16010094340101414705809114010141417dc04040090840103834726404040010f46d0d1c040400900c011c4057058040400900422039c610101002401014347
  | 7, 3, 10 => 0x580404084004051b5c1601010024fc08051705810128090040e0d1c1601010024010149d70580404009005a8015c1601010374ab030347358160341002401015c160101002401015a770584e041a602401015c1603404040010146d7058041d8090040517dc0900c0101414104347058040416700444015c040400312001014347058046780914801015c1601009008fc080347
  | 7, 3, 11 => 0xfc160341002401015c16010092ec050303470580404009015ae0d1c3704009114010143470580404009004780d1c0402401014140c83470101000d5b004050d1c1601010004051b4a8704c040400900405419c1601010005ad6b0347150160102502401015c16010096ac056a83471b86c0e809004050d1c0426002004050c8347058c701010025a9015c100f00911401014347
  | 7, 3, 12 => 0x58040400312001015c166440404055004057058040400914801079c160109e08c01014347058040405e004056c5c160102502401014cf70586a040010146d0d1c16040a5024010145f740c4e0101002401015db0010100240101434701010024210040516dc16010090080101440726410024010f4410d1c16010790400900405705804040096bc01015c1604009114520040e7
  | 7, 3, 13 => 0x5804040090053b039c04040090048e0383276d0040400900509015c040240208401014347040010146d104320d1c610101002452004057058040240200405089c1601002014ab0303470581002401015b30d1c16010b6004051b434705804374012ac140d1c590100300801014347248040400900405451c1000c4500801014347058100244500405145c16010106c809004057
  | 7, 3, 14 => 0x5804040190146d0d1c160400900405104a87059b604009004050d1c040400908401014517058100248400405105c160404a024010145b701010024520140c0c9c9201076004051b43470400900405304320d1c1644804040090140c7010100240314801015db5010df04009004057150160101010c01015c16010100247d080347058042dc012a46d0d1c160100912002004057
  | 7, 3, 15 => 0x58b602401014410d1c16034100240f00405705860040090040e0d1c1644804024010141470586c040090040527dc16010100040e1b45b705804040090140c451c4e010100f0090040570580404009005b9015c1601010004056e0347058040400138c051b5c1601010024010385d70584a02402004050d1c160341002401014327011b700c02004050d1c920400911401014347
  | 7, 4, 0 => 0x59bd1381002401015c0400c0200405030347058046f009004050d1c160400911401014b8705804041bb004050d1c16010760140c1b4347058b7024012a4410d1c161a810148010146d70580404001015ba0d1c043c83e008010143470580402401038240d1c120100300801014347058091140214801015c1603410024010bc0570100914801014140c9c4e0103704009004057
  | 7, 4, 1 => 0x584e040090040518dc160101002401015c0705804024fc080140d1c16010100240503040701010024030040521dc1601009008014ec057058040240101514051c160400906405104347150160101a02401015c16034100240122405705804008010386d0d1c001500400c02004056138040400300801015c16011bf00801014347058046f80900571015c161380412002004057
  | 7, 4, 2 => 0x5810024010384116dc92138040400900405705860040090040516dc16010b704009004227058040400900405719c1601111024012a4347058040400971401015c160101002401039c47059c30101002401045c040400300405708347058570400900405159c1601010004053906d7058100240138c05105c041400900c4f0143470580404001015c11b5cc70101002401014327
  | 7, 4, 3 => 0x10100240300444015c9c04009114010143471500423c1002401015c1601015024010150671b8040e80914801015c160100300405090347058040240200405175c1604001015141b4417058040400912005031c16260450080101434705804024010142416dc040400908405030347059c7040010146d0d1c540101000c010146d70580416809004050d1c1601010024050880c7
  | 7, 4, 4 => 0x58041d809004050d1c10024ff1c0010143470101049803004050d1c040dc10024010145f70580472402004050d1c1601010024010386770580900801038410d1c040403c024010145f7058b1040090040517dc54058043c8020040570586002402004050d1c1601002004051b45b724804040010386d0d1c160100900405050407058040400900405721c0400c0200552014347
  | 7, 4, 5 => 0x5810179ca004050d1c1615c10004051b434705810024450048e039c0400c02004050903470581002401014e4105c160100912001014147011be00c02004050d1c5405804040092a80570100908401014140d1c5405804278090040570000400801014180d196d01009008010143472001002401014320d1c160101017801078347058040240101422051c160404a02405030347
  | 7, 4, 6 => 0x1010004050606d0d1c1602402004051045b70586c040090040e0d1c16128090040505034724804040010146d16dc121381002401014327058040400e0306d0d1c1002403114010383470101017803004050d1c16034100e809004057010100240300405235c160102502419014347150100240300405105c16010100240172c347058100244514805031c0404003008010145f7
  | 7, 4, 7 => 0x24804008010146d0d1c1657410024010143472704e0101002401015c1602445148010141470584e0110f02401015c16010103744800405705804284090040e0d1c9201010024010145f70580473009004050d1c16010b710c012a43470580300801014410d1c16138042600200405701010024030041e0d1c040400900c010148e7058040400900405299c04040090d4050c8347
  | 7, 4, 8 => 0x100373c02004050d1c1002403114010145b705804024014ec05051c1601010374012accf7010100240300405045c160100913c0573834701010024030040524dc16010760245200405705804040090140c175c16010010386d0503470580404009005cd015c1601009008010146771501601010374012adc16010f20940101434705810024700040e0d1c0404009004050c8cf7
  | 7, 4, 9 => 0x580402401015d30d1c16010a1024010145b71501601002004052adc1601010024011c40e70400900405060410d1c16010090140c0903472b44e0101002401015c000580d040010146d60101002401015d20d1c0474409004050503470586c040090040516dc16040090380c1043476440400c02004050d1c1618010024050303470101002401015d00d1c16010100140c1b45b7
  | 7, 4, 10 => 0x403e02445004050d1c0404053024010383471a81000c010146d0d1c000101a00c010143460101502401014320d1c16041d6024010143470586c02402004050d1c1601009004050505d705804040f22240e0d1c16010100240575434705804040090040e0d1c16010020140c1b4347138040400900c01039c0900c4500801014347058102940914801015c160101002401039d47
  | 7, 4, 11 => 0x5a00404009004050d1c160101002401038e270101002401015d80d1c16034980400900405705804040090040575dc16040090140c1045b727004040090040517dc160116502401014347058091c002004050d1c1601098008010145f7058090040e050410d1c16180090040505034705804004051b41416dc16010020140c5c034705804040090043d089c04040093fc52004057
  | 7, 4, 12 => 0x403e12809004050d1c1602401014141045b70581002401014c117dc1601009008011c40570101002484004050c9c16010010146d3443471501601076004051b5c16010100240503067705810004051b44117dc16024020140c10434705804040f22240516dc0d010100240101432724804040050306d0d1c160101002401764057010b723c09004a90d1c5405804040093f0207
  | 7, 4, 13 => 0x5804040090d405101c160101002401770057058040400914801039c16010f200889014347059db1381002401015c1601009008010143470580d04009004052a5c160400911435014347138040240300801015c160101002474004057058042dc092a8a90d1c16010b7024017683470580456002004050d1c1601010008010783470580409401014ab0d1c0404009004050c8a87
  | 7, 4, 14 => 0x150040400908401015c10024031140503034705804024010141419dc042d809004050c83470fc04040030040e0d1c160400911401014cf70101000c02004050d1c16010480080101434705804040050306d2e1c92010010146d0503470580427809004053adc6a04009004050c834701010024030040e17dc4e010100f809004057059de04009004050d1c160101002401774057
  | 7, 4, 15 => 0x58040087d004050d1c16040091c0050303472480404009004050d1c0404009064050c834705804284090140c0d1c1602401014d1104347058100e401014410d1c1647004040010146d705810114020040516dc162004e040090040570580402401015e00d1c16040090040577c347010b7024012a4320d1c1601010024550040570586c040090140c0d1c1636c4e04009004057
  | 7, 5, 0 => 0x1010024010383216dc1601010374192ac3470101002401015e20d1c3f0101000c010145b70585706809004050d1c16040090140c104b8701010024030040527dc161b00900405050347010100f00914801015c162c41002452004057058040140c1b4140d1c0900c4500405050347010100240138c050c9c540581012809004057058047841002401015c1601010004051b4567
  | 7, 5, 1 => 0x584e0101015401015c160400928001014347058091c001014140d1c16010103e8010146d704c04040090040517dc04040010146d3683470107602403004050d1c0402403008010145f7058041400913c0e0d1c0404001015141b43270580479402004050d1c160100900852004057010370400914801015c16790040400900405705804040010146d78dc1613804040090d4057
  | 7, 5, 2 => 0x40a502403004050d1c1636c10024010145f704045004051b4320d1c1601010024011100e7058100240101441159c4e01010024030140c726404040090043d101c16010100240179c0570100900801038320d1c5405804040010386d701010024010f5e60d1c040400300852004057010100f8090040517dc0005810114011100560fc0400c02004050d1c9904009114010f4347
  | 7, 5, 3 => 0x580443c09004050d1c160100900405050347138040240300405051c161a876004051b434705804040dd005e80d1c160400911401014a87058041400913c0516dc16010980080101434705804024011c405051c160400911484004057248040400914801015c040400900c01014a6705880040090040517dc1602405030141043470586a0400900405451c040400900405390327
  | 7, 5, 4 => 0x5804040090048d039c1601010024012ac227150160100900405091c165cc800400900405715016040090040e105c16011eb004051b434705804024020040521dc0402402004050c85b7150161801002401015c1601010024017a80570101000c01015e90d1c16040093e8010144170101010ce1004050d1c59010100242f0383470400900405104da0d1c16010f222405050347
  | 7, 5, 5 => 0x58b702445004a90d1c1601002004057a03471b8040e8090040527dc1601010024012380e71501601002004051b5c16010b7024014043472644e01010024010f5c04040094005200405705804040010146d1a1c162d80911401014347058c40341002401015c1661c4e0240101414705804040090d40517dded01010024010143470101000dec004050d1c160101017801038347
  | 7, 5, 6 => 0x581002445004e3015c04040090380c0c8347058124481002401015c167b80d040090040570fc04040030140c0d1c040400900c0103834716404040090bc0516dc1604009114190143470580404023004050d1c0400c020048901434713804040010146d0c9c040400900c050305f718404040090040e0d1c160100900801110057059910101002401001c5704009004050c8347
  | 7, 5, 7 => 0x58041d802004050d1c0404009004050c9f27058047c402004050d1c160101002401015f070581002401014411a1c160108b0248a014347058047bc1002401015c16010091480101414716404024020bc050d1c1604009114010385b70000404003120010158161380437809004057058040400900411039c160109800852004057058040405e0040516dc160101002401038937
  | 7, 5, 8 => 0x580404009004b017dc0402401038140c834705804054090040517dc04040037d4010143470fc0400c01014140d1c160105e00801014347058040240200405235c161a84e0400900405705804040090041e16dc5405809008010144170100900c010141417ddf401009004050503470580402401014147cdc1604045004054506d70103e28409004050d1c5424804040010146d7
  | 7, 5, 9 => 0x580404043004057e5c16010100240145405705804024020041e0d1c16010102bc0900405705804094010146d0d1c1601009008010148e70586a040010386d0d1c1604052004051b4417011f800c02004050d1c0400c020040544034718404040090040516dc1601002004057dc3470101002401015f60d1c1602445008010383470584e010b602401015c160341002402004057
  | 7, 5, 10 => 0x150100240311401015c04024030080101434705804041fc0040516dc161380404009064057058040400900405461c610100900801014347058100244500405391cb10400900c010143470580400801015fb0d1cad01010024520040570000d04009004050c981601010024017e8057058100245200405305c9901010024010f45f701010024050303216dc16138042dc09004a97
  | 7, 5, 11 => 0x15016010a102401015c1601010024440140c701009004050503216dc040400900c0101451705804041ff02401015c1601009008010141170580404009004057f9c04040f20f88901434705804024020040524dc04040010146d0c85f7150161b01002401015c160101002401015fd70581000c450040516dc04024020140c0c8347010100240314801039c5405804040050306d7
  | 7, 5, 12 => 0x58b718009004a90d1c161a802004051b43471b8160341002401015c161a810024010145f70584e0100900801039c9201010004057ec34715016010010146d051c1601010024010142d70582502401014410d1c6e0103a024010383470586a040010146d16dc160101a024010145670580311402004050d1c16048100244800405705809114020040516dc16034100240113c057
  | 7, 5, 13 => 0x100900405344320d1c0404039004050c8347058042dc09004a917dc00010030040509034605804040090148d031c1601009004058043471380400c02004050d1c16010100240101600704009004051043217dc5405810024050304170108b00c02004050d1c1601009004440141470580402402258050d1c16010100252000405705804040010146d419c16010b6024010145f7
  | 7, 5, 14 => 0x580481809004050d1c04040390042f01434705804040090780c0d1c130101002452004057058041d801015e90d1c1601010024052380c715016010103c889015c1601010024010152f70100900c0214801015c0404205024520040570400911401014180d1e0401010024010143470581010c01014410d1c16012030240101434705810024450380c0d1c160101002401016027
  | 7, 5, 15 => 0x580404055004050d1c54058090040505041718404040090140c0d1c04040090140c0c8b8705804040090040e719c16010100240101595705804041c9006090d1c1601002004ab0803470101002403004052e1c040403e024520040570580400801016080d1c160101a004051b4347164040242f014140d1c16010100240101607705804040090640517dc6e0103a024010145b7
  | 7, 6, 0 => 0x5804024010148e051c16010100240503093705804040090040e27dc990580d040090040570580400405090d10d1c16024450040e0503470580d0400900405051c921a810004051b434701010024030140c0d1c1601010024010160b70116700c02004050d1c161380400c020040570580417801014140d1c1601009004052341478280404009004050d1c160341002809004057
  | 7, 6, 1 => 0x100900c01014140d1c040dc10008010143470000300801014410d1816010b7024012a4677010100240101432159c0426003008010143471840402401014140d1c1604810024010145d7058041d8090040e0d1c1601009008010385f70108f040010146d0d1c16011c90080103834705810024450140c16dc16010f2004050903470580402401078140d1c1601010024050440c7
  | 7, 6, 2 => 0x5809114010141416dc16010102a8051b4347058040240101411051c161a8100140c1b434705804278010146d0d1db0010100240503034705804024010141424dc4e0101002401014187058040410d004051b5c1604045004051b45f70580404009830050d1c1613804040090380c705809114020140c0d1c6e36c1002401014347010090140c050320d1c160680900405104347
  | 7, 6, 3 => 0x580d0400900405045c04040093fc010383470580402423004050d1c54010100240103832701010024030048e039c540fc040400300405705804040090040e299c1601010154520040570100300801014a90d1c16010100240583434704003004051b4410d1c1601002004056b034701010024fa004050c9c16034500400900405705804040dd0041e0d1c16040a502401038347
  | 7, 6, 4 => 0x580449c09004050d1c160100200405078347010100242f0142e0d1c040403a0e40101434701010004051b4320d1c161a8010146d050347058f200801014410d1c6e010100243501434705804024020040527dc1601003008010145f7058043c802004051a1c8f04009004051043470584e010090040e051c1601076024010145b7010100240314805031c100240300405304347
  | 7, 6, 5 => 0x58046f87202401015c1601210040090040570100900c5200405051c16040a5024010145b705804040090040583dc16010de0240101434705810024aa014410d1c1615c10024010145f705a0e02401014140d1c1602445004053443471b8040e8090140c0d1c162780900405104347058100e445004050d1c16040094340101441705810374450040516dc160341002403004057
  | 7, 6, 6 => 0x1010024010141817dc044440300801014347058a502402004050d1c103c8031140101434705810024450140c2e1c1601001014ab09034715016010500244f015c16010bb004051b434705804040090380c17dc1601009008012900570586a04009004050d1c1601015024520040570403c29409004050d1c1601010024010161270580404009006110d1c1613804024020140c7
  | 7, 6, 7 => 0x58dc0341002401015c040403e02401078347010100242f016170d1c92010760240101434731c040400900c01015c160101002401016167010093fc02004050d1c16010b7024012a43471500402402004050c9c9901010024520043d7058040240200405299c1601010004051b54f7058040400900405855c0404009004050c8687058040400900405851c160121300801014347
  | 7, 6, 8 => 0x5804040090061a0d1c5416404040090bc05705804040090140c27dc16011a000801014347058092ec01014410d1c16024450140c0503470580404001014880d1c1601010864010143470584e0100900405345c161380404039004057058100244500405159c16012180040505034701010148010146d0c9c16010090040e0505f705810374012ac410d1c1644804040010146d7
  | 7, 6, 9 => 0x58041d8090140c0d1c1002445004053683470580487009004050d1c161a81002452004057488040e809004050d1c1601009008050305f70108f04043004050d1c1600801014ab10434705804040093f001089c040403c02401038347058b1040090040e0d1c16010103f0201b43470103a024010161b0d1c1601010004054506d70580404009004054d5c040400316001014347
  | 7, 6, 10 => 0x5804024010141427dc1601221004051b43470102502401014320d1c5405804040090041e70400914801014410c9c0404009004058803470580487c09004050d1c5405810024450040e70001604009004050b5816010090080103834701037040090040e0d1e1e010100240101434705a1d02401014140d1c800400900c0101434705810024fa11401015c54058040405e004057
  | 7, 6, 11 => 0x1010024030d4050d1c164f004040090040570112600c01014140d1c121381002403004057150610101002401015c1601010004051b440705810294090140c0d1c161380404009004007058040400900405705c04040030080103834705804040432a8050d1c16010100240103851705804041f50040516dc000580412002004056058042dc09148012a5e220100300801014347
  | 7, 6, 12 => 0x890160101002401015c1601010120010146d701010084010146d0d1c1613804024050301470580404001014221b5c16040093f020104347010100f0090040516dc162c410024010145b7058100240101514105c04040093fc050303470400311401014ab0d1c5401010024050303270580400801016230d1c160101002405030a67059c704009004050d1c16010dd094012ac347
  | 7, 6, 13 => 0x138040400900405369c040f00900801014347058b102402004050d1c372c41002401014347058a502401014140d1c16042260240103834705876004051b4410d1c1601010004051b62570580402401014d117dc16010100e4010145f77b80400c02004050d1c0404043004050c834724804040090040e0d1c040dc10024010145b701010024030040533dc1603410024010140e7
  | 7, 6, 14 => 0x580d040dd02401015c0404009004050c9067150161a810004051b5c160122a0240101434705810128010146d0d1c1604009004051044078a40402401016280d1c1601009008520040e7010093fc01014140d1c5405809114020040570103702402004050d1c5401009004050503270580402401014a6051c0404003008010145b705804040090040589dc160400911401014687
  | 7, 6, 15 => 0x580404009004058c1c168bc040400900405724804040090040516dc1601010024018b8347010100f802004050d1c16010100240e0303470400908401014410d1c1601009004a98b434705804040010146d589c1601009004058b034705804024010162b0d1c1604009004050884170581011452004051b5c0400c0214801014347058040240200405145c160101002401038b87
  | 7, 7, 0 => 0x5804260020040e0d1c040e8090e40101434705804024050301417dc160404a024010146870580404111004ab0d1c9201009008010143470108f040092a8050d1c04040d70240101434705804040014ec051b5c1601010178012ac3470101a02401014320d1c6e010ef024010143472480404003004050d1c160101002632004057058040423100444015c040540900c01014347
  | 7, 7, 1 => 0x582502445004050d1c04040d902401014347034040400900c01015c0404009004053685f7058121381002401045c1601010598010146d7010030080113c050d1c1601009006368d4347058100e469004050d1c9c0101002401038347058048d009004050d1c16010090040e0503471506e0103a02401015c1601010024013603470580400c0214801015c160123302401014347
  | 7, 7, 2 => 0x5804004050906d0d1c6e01003008010143470101002403004052a1c16040010386d1043470586c04039004050d1c043c802004050c834705860040010146d0d1c168e00404009004057010100f0090140c0d1c162c410024050303470580402402004052e1c040400900c8400405705a370101012001015c1615c100245200405705804040090040520dc1601010004051b45d7
  | 7, 7, 3 => 0x58040400900552089c6a0400900c0101434705804260020040516dc040400914801014187010100250d004050c9c16010103c801110057058040400900405001c1002445004050c85f705804040091480e031c16040090053b0144170581002401038c10d1c5405810024450140c705804024020140c0d1c040dc10024050303470fc5704003004050d1c160123902401014347
  | 7, 7, 4 => 0x10980dc02004050d1c16010108f4010143470103c02401014140d1c162c409004050503471b8043d409004050d1c61010b7024012a434705804040090063c015c9c01010024010145b70581011443004050d1c040400300805030347058982c402004050d1c042d80900c0101434701010024010163b0d1c160101002405030517058040423a004050d1c04040092a8050c8347
  | 7, 7, 5 => 0x584e0102502401015c1602401014241043470101002403064050d1c16034b70400900405705810004051b44116dc1601010024014743472700402402004050d1c16138040410200405705804024520040e051c54058091140101414705a3f0107202401015c040dc09004050503470582804009004052adc160101002489078347010b702403004a90d1c16010108f801014347
  | 7, 7, 6 => 0x1010374012ac320d1c1601243024010143470580402401908050d1c16008010146d1043470580402401014d10d1c16010100e4010143470580402401016410d1c990100300801014347150160107602401015c040400900c0138c057058040400900640015c0004003114010145b60100300801014140d1c1601009004050505170581002401014c116dc920101002405030347
  | 7, 7, 7 => 0x5804024020048e039c1601010004051b4677
  | 8, 0, 0 => 0x5804040f2024890143480580404009560010143481b80404009004050c834805804024023f0010143480580404009004059103481641601010024010383480580404009004052a45f8000160101002405030b8705804041f802401014348010100240113c050c83480580404009004054403480580404009004058d434805804040010140e1b434805917010100240101434805804040093f0010145b805804024010146d050348
  | 8, 0, 1 => 0x581059c091c0010143480001601010024fa0040570000404009004053683470581201010024010383481641601010024010145b8058040400956c0101434805804040099140101434800016010090140c05034705810024010140e1043480580402401014200503480580404009120010143481b804040090042f0143480580404009004050883486d016010100245200405805804040093f00101451805804040dd004051b4348
  | 8, 0, 2 => 0x580404009148010142280001002445004050c83470580479410024010143480001601010004051b4347058dc01010024010150680581002445148010143482640404009004050c83480581037409004051043481641601009008010143480005405804040090040e705810024450080101434805804040090040e0303480580404009918010143480101002401014140c8348058040408b0240101434805804040091f401014348
  | 8, 0, 3 => 0x5804024fc004050503481b8040403a024010143480580404009004051743480581201009008010143480105004009004050c834805810024450044f01434891c1601010024010143480580404009005520383480580404009004050305b80581201010024010145b8059c313804040090040580fc040400900c0101434805804040093f00503034805804040090053b0143480580404009005ad014348058040403a02452004058
  | 8, 0, 4 => 0x1601010148010146d70004e0101002401014327058040400900405928348058040424902401014348059910101002405080348058042dc10004051b434832c1664410024010143480580437425024010143480584e0101002452004058058046f810024010383481b81604009114010143480005405804024020040570584e010100240200405805804024020040503034805a480101002401014348058042601002401014348
  | 8, 0, 5 => 0x264160400911401014348058040412602401014348164160100900405050348058100244500405050348058b704009004051043480101002403004890143480584e010100240113c058058040240200552014348059ee01010024010145f80580404167024520040580580404009004057a034832c5901010024010143481501601010024010146d80580404009004052a4348164160101002405030348058040400900405708348
  | 8, 0, 6 => 0x58040405e02401014348058120101002405030348058041d810024010143480580404009008010145f805804040097c4010143480599101010024010383480580492c10024010143480580402402004050903483700404009004050c83480001601025024010143471b8161380404009004058058046f80900801014348264160101002401014408000160400914801014417058042601002452004058058040400900405798348
  | 8, 0, 7 => 0x5405804024010141470584e010100240101414805804040090044f0145f805804024010140c0503480599101010024010145b8058120100900405050348058500400911401014348000160101010c010143472481601010004051b4348058040400914801014a98010107e00900c010143480000404009004050c85f70580404009004057dc3480005405804040090140c7058040411102401014348150160101002401014208
  | 8, 0, 8 => 0x58042dc1010c0101434801010024010140e0c8348058046f810024050303480000001003008010143460580404009004050b834832c1601010004051b434805804040010143d1b43480580404009004059303481b81601010024010145f805810024031140101434805991010090080101434805804040097f00101434805804025cf008010143480580404009548050303482641613804040090040580584e01010024016a4058
  | 8, 0, 9 => 0x580404009004050505f805810024010143d1043480580404009934010143480580404009004058203480101037409004050c8348058046f809004050503480000404003004051b43470584e01010024010141181501601010024fc004058138040400900c010143480584e010500400900405805a2201010024010143480580402401548050503480580404009004710143480586a04009004051b4348000160101a02401014347
  | 8, 0, 10 => 0x599101010024050303480001601010024aa014347000160109e0240101434700016010100250d0040570001604009114010145f705a4f010100240101434805804040090040585c3480101059c0900c010143480584e0101002403004058059c3010100240101434800016010f2008010143470101002401014329383482641601010024010145f805804040095bc010143480000423c10024010143470580404009004ab080348
  | 8, 0, 11 => 0x580404009004056b03480599101009004050503480580404250024010143481840404009004052a4348010b723c10024010143480000404009004050c83470580414010024010145f81b8161b010024010143480fc16010100240103834815059058040400900405805804040090080101434800010024030040510434705804040f2004051b434805804040090040e478348010980400900c0101434805804041c902401038348
  | 8, 0, 12 => 0x1501601010024010140c805804040090040594434805804040090040507834815016048040400900405805804040090040e0c834800016010092ec010143470fc1601010024010145b8058100244500405038348058103c80900405104348058040400900c010145f8058042dc10024aa01434805804040f2024010146880001601010374012ac347059ee010100245200405805804040095bc520040580101002403004052a4348
  | 8, 0, 13 => 0x58dc01010024010145f80580404009004059543480580484c1002401014348058040400900489038348000040400914801014327000164480404009004057058103740911401014348058040400900405950348010b704009004050c834805804040090040594c3480580404009004059483480001601002004052ac3471b816010100240101434805804040090085200405805804040090042f0383480fc160100900801014348
  | 8, 0, 14 => 0x264160101002401014348058c7644040400900405805804040097b0010143480580404009004050503480580402402004050c83480580426010008010143480001601010024fc08034705804040090042f0145b80580404009004057a43480001601010024010151470584e01010024010140e805a5701010024010143480580495810024010143480580404001014ab1b43480580404009004050c85b8058040400900444014348
  | 8, 0, 15 => 0x16010100240101422796c1601010024010143480fc160101002405030348058040400900405968348058040400900405964348058040412b004051b43480580404009004052383489601601010024010143480580402402004890143480581002401014ab1043480584e01010374090040581b816010100245200405805804040096800101434805804024020042f0143480580404009004890145b80001601076004051b4347
  | 8, 1, 0 => 0x58b70400911401014348058040425c024010143480580402402004054403482641601010024520040580580404009148010141480101059c093fc0101434805804040097d4010143480fc16010090040505034805804040090040588c3480580404009004050385f8058040400900405044348058041401002401014348000160101002448004057000040400908401014347058040403a02401038348058040400914801110058
  | 8, 1, 1 => 0x58040e80900801014348058049781002401014348058040400947c010143481b899010100240101434800016010100040e1b434705804040dd024010145f832c0404009004050c8348058040403a024010145b80001604009114520040570584e010100240103834805804040090140c0c834805804040090040597434815016644040400900405805804040010146d4a83487b8040400900c01014348184160101002401014348
  | 8, 1, 2 => 0x16040090040e1043470580426010024010383480001601010004051b45b79801601010024010143480580422c09008010143480580404009004054dc3480584e010b7040090040580001601010024010145d705804024010bc05050348058040425f024010143480580404167024010383480580402401014140c83480101002403148010143480580414010024520040580101002403008010143480001601010024014ec057
  | 8, 1, 3 => 0x580426010024010145b80580402401014148d43480580459c09008010143481b8040400900c010143480580404009004a903834862c1601010004051b434805804025ab00405050348010103c809004050c83480580404262024010143480001601002004051b434701010024030044f0143489841601010024010143480001601009004050903470584e0100900801014348058040400900c52004058058040240122405050348
  | 8, 1, 4 => 0x10100240300405050348058040e8090040505034862c1604009004051043480580404009004052a45b80580404009004050383480581002445004050f4348058042dc10024010145f8000160240200405104347058042600900801014348010980dc10024010143480009201010004051b4347058b71801002401014348058982c41002401014348058dc0101002452004058058040403a024050303480001604009004051045b7
  | 8, 1, 5 => 0x584e010090040505034805804040090040546434800016010a1024010143470580404009004059383480580404009004052983480580402401014148a034805804040dd0240101434800016010100140c1b43470001002403114010143470580404001014201b43481503f05804040090040580580402402004052a434805810024010146d1043480580404015024010143480584e0101002405030348264040400900c01014348
  | 8, 1, 6 => 0x58044440900801014348058042601002405030348058103c809114010143480580404009994010143481501601010024010143280581002401014201043489901601010024010143480580404009148010140e800016010010146d050347010500400900c01014348058040411b024010143480584e01010024010143d80101002401014ab0c834898c160101002401014348058040416702405030348058042dc1002401014678
  | 8, 1, 7 => 0x580404009014a9030348058042600900405050348059870101002401014348058042dc10024012a4348150160101002401224058058040400914801014a6805939010100240101434805804040dd0245200405800016010103c889014347058042d810024010143480004e01010024030040570001601010024011c40571501601010024010bc0580599104810024010143480580459c090040505034800016040090140c104347
  | 8, 1, 8 => 0x58c71380404009004058370040400900c010143480584e010103c8090040580580402401014a905034832c1601010024010145f80586a01010004051b43480580404009004050f45f8058040400916001014348058103c84a02401014348059ee010100240103834805804040090040599c3481b81601010024010149f805804040fc004051b4348058040400900405998348058040400900571014348000160240101414104347
  | 8, 1, 9 => 0x1641601010004051b43480581002445004052ac3480003f0101000c010143470580404009148015c4058059ee01010024010145b8058044980900405050348058040400900405738348000040400900c010145f705810024fc00405104348058040400914801038348058043bc100240101434800016010100245200405705804040090080103834805a22010090080101434805a680101002401014348058042dc1002401014348
  | 8, 1, 10 => 0x580402402148010143481b81601010024010383481641604009004051043480000404009004050c85b7058042dc100245200405805804040f2024010145f80580404009004052380e805804040030080101434805804040090044f0383480580404009008010145b805804040090140c9a4348058046181002401014348058040400949401014348059ee010090080101434815016010100e80900405800004040090040e0c8347
  | 8, 1, 11 => 0x62c0404009004050c834805804024010164c0503480001601010024011100579b016010100240101434805804040090044f0145b80000402402004050c83470584e0101002401014ab80005405804040010146d7058049ac100240101434824816010100240101434805804040010140c1b434805804040f50240101434801010024030040503834805a6a010100240101434800016010500244f0143470581201010004051b4348
  | 8, 1, 12 => 0x1b81601009008010143480101046c0900c0101434800054058100240101441705804041330240101434815016010980400900405805810024010140c1043482641601010024010383480580404001548051b434800059010100242f01434705804040090040e050348059ee01010024050303489b416010100240101434801010024010146d0c83481b81601010024010145b805804024020044f014348010103740900c01014348
  | 8, 1, 13 => 0x150160101002401014a982701601010024010143480580404009148050303480580404009004052ac5f8058040400900805030348058040423102401014348059ee010090040505034805804040090048e0383480001601010024010783470001601010024010148e7058046f810004051b43480001604009114010383470fc1615c10024010143480001601010178010143470001601010024010148d70580404009004058b4348
  | 8, 1, 14 => 0x580402452004050503480001604009114010145b705804024020040505034800016010100240101411705804041a6024010143484e4040400900c010143480580404009148014240580581002401548051043482641601010024010145b800004040090140c0c8347058041401002401038348000040400900c010143470580404009004050505b8058043c8a1024010143480101002401014200c8348000610101002401014347
  | 8, 1, 15 => 0x580414010024010145b8000161a810004051b43475e816010100240101434805804040090040534434805804024024c8010143480580404009004054506d80001613804040090040e7000160244500801014347058040400900c010383480580404009004051083480000402401014140c83470580404009004059b834832c1601010024520040580580404009148010143d8059be0400900405104348264160100900801014348
  | 8, 2, 0 => 0x5a7101010024010143480581002445004051b4348000040400900c520040579c0160101002401014348058041400900801014348058040240113c0505034832c6e01010024010143489bc160101002401014348010b70400900c01014348058040400947c01038348058c701010024010143481b816010100240503034805804042310245200405862c1604009114010143480599101010004051b434805804040f202401014348
  | 8, 2, 1 => 0x62c16138040400900405805804040f2024520040580001601010024010385f7264160101002405030348059bd010100240101434805804040090140c0503480001613804024020040570580402403008010143480580404009004052c034805804040099c8010143480006e0103a0240101434701010024fc004050c8348058dc01010024010383481b8160100900405050348058040400900c010145b8058042601002401014a88
  | 8, 2, 2 => 0x5a7301010024010143481640404009004050c83480580404009004052ac34826416010090040505034805810374a50240101434805804040090140c964348488160101002401014348058dc01010024010145b80584e01010024010146d805804040090040586c34805804040090040518c348058121381002401014348000160400911405030347058100244500405080348058c701010024520040582640404009004050f4348
  | 8, 2, 3 => 0x58040400900c050303480584e010101c809004058058042dc09004052a43480580414009004050503480584e01010024010142088a41601010024010143480580404009004056143480001601076024010143470580404009006360143480001601009008010145f70584e010df040090040580fc160101002401014568150167b80404009004058000160244500405050347058041401002405030348058dc0100900801014348
  | 8, 2, 4 => 0x58040400914801014ab80fc1601010004051b4348000540101002401014327058045c81002401014348000160101002401014a6701010024010140c0c834805810024453f00101434805804040090040582434805804040dd024010383480580404009004051b45f80480404009004050c834805804040094ac0101434832c040400900c010143481501601010024020040580001613804040090140c79d0160101002401014348
  | 8, 2, 5 => 0x164040403a024010143480580404009004050805f80101002401548050c834805804040090e40101434805804040dd024010145b815016010100240113c058010100240101432368348058040240200405038348058dc010100240503034801010024fc0840101434805a3713804040090040580580404009004050385b800016138040240101414705804024030040505034800004040093fc01014347058040427502401014348
  | 8, 2, 6 => 0x11be04009004050c8348058045c8100245200405805804040010bc051b43480580404009004052ac8780584e01010024fc004058058043740900801014348164160400911401014348058dc010090040505034800016010100240103834705804040010146d0c83480580404025024010143480001601010024050305f71506e0580404009004058010103743c0240101434805804040f2024010783480fc160400900405104348
  | 8, 2, 7 => 0x5804040090140e030348058042dc100240103834805810024010bc05104348000040403c024010143470580404001015141b43481509905804040090040582641601010024350143481501601010024010141480581002401014410c83480580404009004059e03480580404009004e30143480580404009004059dc3480580404001224051b43480001601009004050505f705a760101002401014348010103c80900c01014348
  | 8, 2, 8 => 0x580404009004059e4348058040401a02401014348058040400900405390348058db01010024010143480000404003008010143476440404009004050c834805804040093f0010145f80581002401224051043480001601010024520040e7164161380404009004058000540581002445004057000160100900801014347000040dc10024010143470581002445004050303486d4161380404009004058059db0101002401014348
  | 8, 2, 9 => 0x58042dc090080101434837013010100240101434805804040099ec010143480101002403004052ac3480009201010024010143470581002445005520143480580404009004055c0348058040403a004051b4348058042dc10024010145b80580404009004059e83480580461810024010383480580404009004051b434815016010500400900405805804040dd0240503034805880010100240101434805804024010140e050348
  | 8, 2, 10 => 0x1601010024050303470fc160101a02401014348058100e809004051043480580404072024010143480584e01010004051b434862c1601010024520040580580427810024010143481641601010024010145f805a6a0101002401038348059be04009114010143480001601009008520040571501601010024030040580584e01010024010140c805804040f200801014348058043740900405050348058040400900405520348
  | 8, 2, 11 => 0x32c1601010024010383480598701009004050503480584e011be0400900405805804040090043d0383480581201010024010145f805a3701010024010143480009c01010024010143471b816010b7024010143480001601009004050503470580404167004051b4348150163700404009004058000160109800801014347058045f010024010143480584e010100240154805805804040016b4051b43480580404009148010146d8
  | 8, 2, 12 => 0x580404009004050f45b8058042dc090040505034805804040094100101434805804040093f00101434805a7c0101002401014348000040400900c010383470581059c09004051043480580404002004052ac3480001601010024520140c70001604009004053043470001601010024012380e705804040092ec0101434800016040010146d1043470580426010004051b4348058042dc10024050303480580404009004050305f8
  | 8, 2, 13 => 0x5a7e010100240101434805804040f202401038348000040400900c010145b75e81601010024010383481501601010024010140e832c1601009008010143480580402402004050f43480589804009004051043480586a0101002401014348000160100914801014147058040400910c010143480580404009004059f434832c1601010024010145b8058dc01015024010143480fc0404009004050c83480580404001014a91b4348
  | 8, 2, 14 => 0x5804040010146d7ec34805804040dd02401014cf862c040400900c01014348058040400900405a00348000040403e0240101434705804040093f0520040581501601010374090040580001301010024010143471641601010024010143480000402403008010143476d416010100240101434805804140b7024010143480581002401014a9104348058041d810004051b43480101002401014329fc3480001631c0404009004057
  | 8, 2, 15 => 0x1641601010024520040580fc160400911401014348000160101002435014347000160484e0400900405732c0404009004050f434832c16010100240503034805804040090143d030348058043c8090080101434805804a0410024010143480599101010024010145f805804040096dc010143480001620010024010143470101002403004051b434805804040f2024010145b80101002401224050c83480001636c1002401014347
  | 8, 3, 0 => 0x15016010b7040090040580581201010024520040580000402403004050503470581002445004050c834805804040dd024012ac348059ee01010004051b43480117c0400900c0101434805804040090040e6143481b816010100e401014348058040419302401014348058040400900405368348000040400900c0503034732c1601009004050503480580404009004ab03834801010024030040508034805804024010143d050348
  | 8, 3, 1 => 0x580404052004051b43481380404009004050c8348a0c1601010024010143480580402402004052ac3480580404002004051b43480009901010024010f434705804040090040e82434848816010090080101434805804040f202405030348058040400900405090348010100240101432a083480fc16138040400900405805810024450042f0143480001601015024010143470580404009004052ac5b8058040419b02401014348
  | 8, 3, 2 => 0x58040400113c051b43480101059c09004050c83480584e01010024010143280580402401014146a834800016010100248400405705804040091480154805801010024033f00101434805804040010146d6b034805804040dd02419014348000160340404009004057058043c8090040505034805a3f138040400900405800004040010146d0c8347058040240101414344348164990101002401014348058100244500489014348
  | 8, 3, 3 => 0x584e01010024012240581b81601010004051b434805804a1010024010143480580404009004057683480001002401014410c83470109804009004050c83480fc1601010024010145f8058041d809004051b434800016010b60240101434705804040f237401014348058040400973c01014348058046f81002452004058058100245200405104348000161a810024010143470584e01010024010bc058058100240200405104348
  | 8, 3, 4 => 0x5804040010146d7a43480001601010004054506d70580404009004050c85f80001601010024010385b705804040a1024010143480101002401014a90c834800016010100240138c057058100240113c051043480580404009014ab030348164040400900c01014348058040408102401014348000160101002419014347058040400900405a14348058100e809114010143480580459c092ec0101434800016010b7024012a4347
  | 8, 3, 5 => 0x10103c83e024010143480580404009004890145f8048040400900c01014348a181601010024010143480001604045004051b434762c1601010024010383482641601010004051b434800016010090080103834705804040090042f0145f80599101010024520040580580402401014ab05034805804040010146d05034801010025b700c01014348150cb05804040090040581501601010024010143d81b8160400900405104348
  | 8, 3, 6 => 0x580414010004051b43480001601009008010145b70581002401014141043480581059c091140101434805804040dd004052ac34805804040090040e1b43480005401010024030040578a4160100900405050348058046fc10024010143480584e010100244800405801010024030040503034805804a1c100240101434805812010100240101493805804024018d8050503480584e010100e809004058000160101002401014e47
  | 8, 3, 7 => 0x5850040090040510434800004040090040506034705804040090040540434800016010100240e03034705804041c9024010143480580404009004200383480001613804040010146d70580404003004051b4348a2016010100240101434862c16010090080101434815016010103c8090040580580404009004051b45b8010100240300552014348058980400911401014348000160100300801014347264160400900405104348
  | 8, 3, 8 => 0x580404009004050805b80581002403004051043480584e010980400900405805804040090140c9dc348058040400900405a2834800016010090040e0503470584e01010024010145d805804040090040e5e434805804040093f005080348a241601010024010143480584e0101059c09004058058040403a024010145f80fc160101002401014348011be0400900c010143480580402402004051b43480581002445004052a4348
  | 8, 3, 9 => 0x1601009004050505b7644040400900c0101434805804140100244f0143480fc1601010024520040580584e0101002401014a98058040428b024010143480001601010004051b45f70001601009008050303470580402402004050803487b80404009004050c83482480404009004051b4348000000580d040090040560580404009004059fc3480001601010024050305b7058dc01010004051b434805a3f0101002401014348
  | 8, 3, 10 => 0x5804040096ac0101434800016010090040534434700016010100e4010143470580404009004054503480001604009004051045f70580426010024010145f862c16010090040505034805804024020048a01434805804040090140c5c03486d016010100240101434805804040090140c1b43480101002452004050c83480101002402004050c8348150160101002401014ab805804040093f00103834862c160101002405030348
  | 8, 3, 11 => 0x58040400914801014328
  | 9, 0, 0 => 0x1604009114010143472641601010024010143480580404009004050503481b816010100240101434805804040090044f0143480000404009004050c8347058040400914801014348058040400900801014348059ee01010024010143480580404009004052a43480001604009004051043470580426010024010143480580404167024010143480001601010004051b43470584e0101002401014348058040403a02401014348
  | 9, 0, 1 => 0x1601010024010383470580404009004052ac34805804040f202401014348000040400900c0101434732c1601010024010143480580404009004050f4348000160101002452004057058042dc100240101434800016010100240101434705804040dd024010143480580404009004050383480001601010024010145f7058dc0101002401014348000161380404009004057058040400900c01014348058041401002401014348
  | 9, 0, 2 => 0xfc160101002401014348059910101002401014348058046f8100240101434805804040090055201434800054058040400900405705804040090040503034805812010100240101434816416010100240101434805804040093f0010143480001601009004050503470001601010024050303470580404009004050803480580404009004051b434862c1601010024010143480001601009008010143470001601010024010145b7
  | 9, 0, 3 => 0x5804040090048901434805804040090042f0143480580404009004050c8348
  | 10, 0, 0 => 0x160101002401014347
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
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
  | 0, 0 => 0xafaf5d0082010afafcf80208005687a82b29f445687e40aca7f01cbcbbee7b2ffdcbf8dfb9ecf7ffff000fffa801ffea023ffe940afaf5d0082010afafcf80208005687a82b29f445687e40aca7f035956ebacbe59f594bf3eb2f97ee5e5df73d97fee5fc6fdcf67bf
  | 0, 1 => 0xafaa4d57f1ebcafad0315fc5a04686882309a004680e408c26103ffebbffff7ffffff40c7ffd68053548a29a0d30535a060a68340ffffff8082010fffffb00208007e85703f28fe47e86800fca2d02bebd755fcfaf2bebf3e57f3f99fff5dffffbfff5f5a062bf8b40
  | 0, 2 => 0x5055b2a80e1435052fcea03a5fffffffc0410087ffffff0104003f43d41f94fa23f43f207e53f8005e01f035806e05e00fc0d600fffff5d0082010ffffcf80208007ffd77fffefffffff9bffffbffdcbcbbee7b2ffdcbf00c39ec601fa1fe0fca7f91fa1ff03f29ff0
  | 0, 3 => 0xfffaeffffdffffffd031fff5a0397977dcf65ffb97f1bf73d9effffebbe0200043fff40c0080001fa1fe0fca7f91fa1ff03f29b40fffaeffffdfffffff37ffff7fffe87f82b29f447e87fc0aca7f035956ebacbe59f594bf3eb2f97ea0a145fefbfdea0a060ffbefff
  | 0, 4 => 0xfd0ff07e53fc8fd0fc81f94fe057d7aeab69f4c57d7e7cada6d03f43fc1f94ff23f43fe07e53fe0a5e15f53582eea5e06fd4d603fafaf5d56d3e98afafcf95b4fe0397977dcf65ffa92d1b75259affdbdffe0208043dbfbff8082000a4a15552592cea4a469d4964bf
  | 0, 5 => 0xd655ba8002000d652fce000800397977d4d64bbb97f1bf53592fc0014400008000000bf3800297ffff5dfafe3d79fffa062bf8b40afaf5d57f3ebcafafcf95fcda057d7aeabf9f5e57d7e7cafe6d03ffebbffff7ffffff40c7ffd681fff49afffbd79fffa063ffeb40
  | 0, 6 => 0xffaffd0082010ffafff80208007fffffc0410087fffe7c01040035956eaa4ba59f594bf3a92e97fffffffffffffe0010040000200afaf5d57f3ebcafafcb15fcfe00000003fbeff78000000fefbffffeabb5ffc7ff3feb40c7ff16815f549aafe3d795f5e0f2bf8fcc
  | 0, 7 => 0xffffffd7f3ebcfffffff5fcfe67fffffc0410087ffffff0104001cbcbbe0200041cbf8df8080001ffffff0104021ffffffc041000fffaeffed1fd8fffd031fb45a07e87f800010007e87fc00004002bebd755b4fa62bebf3e56d3f80e5e5df73d97fee5fc6fdcf67bf
  | 0, 8 => 0xd4a5b56a83950d4a2fb1aa0e587fffffdcf75ffeb2d7f7525dafebea0015fc5002be940457f12815f5ebaafe7d790c159d2191e8cafaf5d57f3ebcafafcf95fcfe63929755cb65f7b92f1a772d9efc001ffe000affc002bfb8002d7fffffff73dd7fe0010040000200
  | 0, 9 => 0xd405b06a03940d402f81a80e587fffffffffffffffe818fffad03ffebbffff7ffffff40c7ed1681acab75525d2cfaca5f9d4974bfffaffd0082010ffafff80208007ffc003ffea007ffa808fffa503febff5fb4ff6000200800004015f5ebaafe7d795f5a062bf8b40
  | 0, 10 => 0xfff80057f1400fff50115fc4a07fffffebf9f5e00040100000802bebd755fcfaf2bebf3e57f3f980000000000001ffeffbffffdffafaf5d0082010afafcf80208007ffffffffffffeb2d7f7d65faffdbdfffefbeffc0020080000401febff5fefffdffebff9ffbffff
  | 0, 11 => 0x72f2efb9ecbff00080200001007fffffffffffffffffffffffffc0000000000000000bf3800297fffffff0104021ffffffc041000afaf5d57f3ebc00080200001007faffd7fbfff7ffaffe7fefffffffffffaebe5dfffffffebaf97f5f549aafe3d795f5e0f2bf8fcc
  | 0, 12 => 0xfffffffffffff00080200001007e87f80097013fe87fc0025c03d41428aa03050d4140c1a80c066a5415a53402e8a5406f14d003c00051000020000000c800008004686882309a004680e408c26103fffffee30af63ffffffb8c2f61fff000fffa801ffea023ffe940
  | 0, 13 => 0xffffffffffffffffd031fff5a07fffffff69fec7fffffffda7fc141428aa03050d4140c1a80c067fff000fda2801ffea023f689405050a2a80c1435052fcea03a5ffffc517ffeaa1fffa98bfffa5cebea0015b45002be940456d1281ffffffffffffe0010040000200
  | 0, 14 => 0xf6f7ff8082010f6feffe0208007eaff97f2ffe5feaffc3fcbffce3ff47f1efd0de3fc73fc7bf09fedeffff7df7ffedfdfffdf7fbfffffff8082010fffffb00208007e87f83f29fe47e86800fca2d03ffffffffffffe182b3a4323d19fff000fffa8015f4a022bf8940
  | 0, 15 => 0xfffaeffffdffffffd031fff5a03979269cf655e397e01873d8c029a9d754f8eaf29abb3e53e3f1845449a23c1578455c0f08f078c00051000020000000c8000080057d7aeabf9f5e57d7e7cafe7f33febff5ffcfff3feb40c7ff1680e5e5df73d97fee5fc6fdcf67bf
  | 1, 0 => 0x22a24d11e0abc00080200001007fffffc0410087ffffff0104003f43fc1f94ff23f43fe07e53fe1fffffffffffffacb5fdf597ebf5050a2a80c14379f5316f370b9b801701c205e438071807081ec3f43fc1f94d003f43fe07e53281fff155fffbacfffee6bfffedff
  | 1, 1 => 0xffffff8082010ffffffe0208007ffffffffffffc684e508c269000000000000001cbd8d7b9ecb7ffff5dffffbffffffa66fffeb73ff5ffaff7ffefff5ffcffdffffc202882101c00420164084072021814610c8e092180b324323918a0a14552582cea0a060d49603f
  | 1, 2 => 0x72f2efb9ecbff72fe37ee7b3dfeb2add7597cb3eb297e7d65f2fffebff40208043febffe0082001fff5dffffbffffffa062bf8b40fffaeffffdfff00080200001007fffffd4470a9fffffff511c0cc0014400008001414bf3a80e97f5f5ebaafe7d795f5b962bf9b40
  | 1, 3 => 0xfffffffed3fd800080200001007fffffff69fec7fffffffda7fc2343441184d002340ff3c6139ffffffff535d2efffffffd4d74bfffffff8082010ffffffe02080057d7ae94470a9d7d7e7c511c0cffffffee7bafffffffffb9eef7fff5ffaffe7ff9ff5fff3ff9ffc
  | 1, 4 => 0xafa80056d1400afa50115b44a0000000000000014d280829a0503ffe001fff5003ffd4047ffd281fffffffffffff0815942101e80ad5f52d65fe8bad5fc87597fe1fffffffffffffffffffffffed03f43fc1f94ff23f43fe07e53fe15f5a30afe68015f4f9b2bf9940
  | 1, 5 => 0xffffffffffffffffffffffffffd7d7aeabf9f5e57d7e7cafe7f33fffffe0208043ffffff8082000e5e5df8d22820e5fc6fe34884022a24d11e0abc22ae0784783c66b2add7597cb3eb297e7d65f2fdc00b80e102f21c038c03840f61ff5ffaffe7ff80010040000200
  | 1, 6 => 0xffffffffffffffffffffffffffffaffd7fbfff7ffaffe7feffffebebd74430aa62bebf3e10c2f015f5ebaafe7d795f5f962bf9fc0a6a75d53e3abc860ace90c8f467ffd77fffefffffff9bffffad03fea001ffc5003fe94047ff1280e5e15573d92cee5ec6bdcf65bf
  | 1, 7 => 0xffffffffffffffffffb1fffff857d7aeab69f4c57d7e7cada7f03ffebbffff7ffffff40c7ffd681fff000fda2801ffea023f68940fd0ff07e53fc8ad0fc81594fe028285154960b3a82818352580ffffebbffff7ffffff4cdfffd6e653548a29a0d300010040000200
  | 1, 8 => 0xfffffffffffffffffffffffffffffc003ffea007ffa808fffa503ffffff5fcfaf3fff40c57f1681ffffffffffffffffffffffffffd650aaeb2d967d650001acb4007fffffff69fec7ffe818fda2d00001d74000aaf0002b3a0002d19fa1fe0fca7f91fa1ff03f29ff0
  | 1, 9 => 0xfffffffffffff00080200001007ffd77fffefffffff83cfffbf32bc3d615dcfab2bc3f325773f99ff5ffa0104021ff5fff0041000ffffffffff410ffffffffffca05353ae8041008535767c0104003ffebbffff7ffffffcdffffdffffff5dffffbffffffa063ffeb40
  | 1, 10 => 0xffaffd38c2bd8ffafff8e30bd87ffffffffffffffffffffffed03fffffffb4ff63fffffffed3681fff5dffffbffffffa063ffeb40afaf5d57f3ebc840aca1080f400002880001000000166400052300a803406800d00a801e01a00195f5ebaafe7d795f5f9f2bf9b40
  | 1, 11 => 0xffffff8082010fffd0300200007e87f83f29fe47e87fc0fca6d03fffffffffffffffffffffffffffffebaffffd79ffff9f3ffffccfffdbaffff400fff7fdffffca00000002bb8f560000000aee3f33fffffea6ba5dfffffffa9ae97f1a1a208c268011a03902309840
  | 1, 12 => 0xfffaeffffdffffffd031fff5a043028c2191c1243016648647233ffffffaebe5dfffffffebaf001ffffffffffffea4b46dd4966bffffffffffffffd40afa1a80f5857d7aeabf9f5e4684e508c26902bebd740208042bebf3e00820015f5ebaada7d300010040000200
  | 1, 13 => 0xffffffb9eebffffffffee7bbdf8000003fbeff78000000fefbffdcbcbbee7b2ffc0020080000401fa1fe0fca7f91fa1ff03f29ff0fffffffed3fd800080200001006eaed9770faa1eea8fc3dc3e1cffea001fb45003fe94047ed12815f5eba03450695f5f9f00d148c
  | 1, 14 => 0x5002ff7dfef0050007fdf7ffeb2add4a293446b297e728a4d03f43fc0e10af23f43fe03842f60b6b1555a79aceb6a669d69e4fffff8007ffd400fff5011fff4a07fffffffffffffffffffffffffc0bc03ea6b05dc0bc01fa9ac07fffffff73dd7fe0010040000200
  | 1, 15 => 0xffffff8082010afafcf80208007ffc002b68a007ffa808ada25008a89344782af08ab00c11e0601edeffff7df7ffedfdfffdf7fbfffffffd6d3e980008020000100000000000000057d3e6cafe7732bebd755fcfaf2bebf2c57f3f815f5ebaada7d300010040000200
  | 2, 0 => 0xfffffffffffffffffcf9ffffe67fffaebffff5e00040100000803ffffffffffffc0020080000401edeffff7df7ffedfdfffdf7fbfffffff8082010ffffcf802080057d7aeabf9f5e57d7e7cafe6d01cbcbbee302f61cbf8dfb8c0f61ffffff0104021edfdffc041000
  | 2, 1 => 0xfd0ff07e53fc8fd0fc81f94fe07ffd77fffefffffff998fffbfc3dbdfffefbefff596bfbeb2fd7ffff5dffffbfffff5a063ff8b40fffa4d7ffdebcffff079fff7e67ffd77fffefffffff9bffffbffffffffe0208043596bfb8002000e5e5df73d97fee5fc6fd4d66bf
  | 2, 2 => 0xfffae07ffdfc8ffff311fff7f86b7adfc0410086b797ff0104002bebd755fcfaf2182b3a0002401ffffffffffffea0b064d406233fffdbad7f3400fff7fdf5fcca07fffaebffff5e7ffe818fffad03fffffffffffffffffffffffffe4004802081510401c000820780
  | 2, 3 => 0xdf5dbaef3fd67df53fcfbcfe7fc20288210180042006408406001cbcbbee7b2ffdcbf8dfb9ecf7fffffffffffffffffa66fffeb73ffffffebaf977fffffffaebe5fd7d4042bf8e1257d382cafe373000000000000000000000000001fffffffffffff1a13942309a40
  | 2, 4 => 0xad0f505653e88ad0fc81594fe057ffafebfff5fd7ffe7faffff3ebebd755fcd042bebf3e57f3281ffffff511c2a7ffffffd44703372f2efb9ecbff525a36e0001007fffffeb69f4c7ffffffada7f02bebd755fcfa62bebf3e57f3f81fffffffffffffbeb7fdf79feff
  | 2, 5 => 0x29aa4514d069829ad0305341a07ffc003ffea13fffa808fffa53c0bc2be06b05dc0bc0df81ac07ffff000fffa801ffea023ffe940d655baeb2f967d652fcfacbe5fa8285154060a1a82818350180cffffffffffffffffffffffff681fa1fe5fca7f97fa1ff0ff29ff3
  | 2, 6 => 0x7ffc003ffea007ffbe6cffff732bebd755fcfaf23427284613480e5e5df73d97fee5fc6fdcf67bfffaffd7ff3ffcffafff9ffcffe5687a800010005687e4000040000000000000003ffdff7d7f3b99fff145fffa801ffea62fffe940
  | 2, 7 => 0x7ff8002bd8000afee000b586b2add7597cb3fffbfefffff7fc001d540008a600023280002401ffffffffffffffffb963fffb40fffffffffffffd65afee000900000000000000014d2808fffb7fffffd75fffd043ffff3e7fff280000000fefbfde0000003fbefff
  | 2, 8 => 0xffffff8082010ffffffe0208007e87f83f29fe47e87fc0fca7fc3dbdfffefbeffe182b3a4323d19acab75de7facfaca5f9f79fcffffffffa88e153ffffffea23819800000000000015fa82f2bf853d41428aa03050d4140c1a80c067fffebaffffd79ffff9f3ffffcc
  | 2, 9 => 0x72f2efb9ecbff5058326a03119d7ffafebfff5f80040100000803ffffffffffffffff40c7ffd6815f5ebaafe7d795f5f9f2bf9fccfffffffffffff090902010412000000000000007ffbfefffff7fffffffe1249043ffffff849208012100008208001202000208040
  | 2, 10 => 0x2f00f81ac03702f007e06b007b97977dcf65ff800401000008000bc03406b00d00bc01e01ac019fa1fe0fca7f91fa1ff03f29ff00007ff8002bff000afee000b5ffffffffffffffb97f1bf73d9effffffff5b4fa63ffffffd6d3f81fa1fe0aca7d11fa1ff02b29fc0
  | 2, 11 => 0x7ff8002bff000afee000b5ffffffffffffffffffffffffffffffe281fff5503ffd4c47ffd2e005e01f035806ea5e06fd4d603fafaf5d57f3ebcad0fca1594fe0000000000000000000000000003ffe001fff550fffd4047ffd2e75f5eba23c55795f5f9f08f178c
  | 2, 12 => 0xfffffffffffffafafcf95fcfe67ffffffffffffeb2d7f7d65fafff57fcbf97ff2ff57fe1fe5ffe7ffffffffffffe00b004c006203f6f7fffbefbfff6fc031efb5807ffffffffffffa80419050008c000028a000050c000bf3800297ffff48afffad31fffa063ffeb40
  | 2, 13 => 0xffffffffffffff6fefffefbfdf800000000000014d280829a0503fffffe430aa63ffffff90c2f01fffffffffffff5f5f9f2bf9fccfffffffffffffffffcf9ffffe60003ffc0015ff80057f70005afff43fc1f94fa23f43fe07e53f81ffffff51042a1ffffffd441030
  | 2, 14 => 0xffffff808e013ffffffe023801d7d7aeabf9f5e000401000008000bc03e06b00dc0bc01f81ac01ffa1fe0fca7f91fa1ff03f29ff0fffffffffffffffff37ffff7fffffffffffffffffafff7feffffff43fc1f94ff23502be06a03d6053548a29a0d30535a060a68340
  | 2, 15 => 0x75d0002abc00080200001007ffc003ffea007ffa808fffa5000000000000003ffdcd7fffdbffff5ffafda7fb1ff5fff3f69ff0ffffffb8c2bd800080200001007fffffe349a087ffffff8d2610234344000080023407200002001fff145fffaa87ffea62fffe973
  | 3, 0 => 0xfff80ffffd437fff507ffff4a7fe87f83f29fe47e87fc0fca7fc2343441184d00234072046130815f5ebaafe7d795f5f9f2bf9fccffffff8082010ffffffe020800000000000000010520082180403fffffffb4ff63fffffffed3fe1acab75d65f2cfaca5f9f597cbf
  | 3, 1 => 0xfff7fdee7badf8000003fb8ff60000000fee3ff000000000000000008d3800097f5f5ebaafe7d795f5f9f2bf9fccfffffffffffffffffffe02090028285154060a1a82818350180cc0000000000002b6972456d32815f5ebaafe7d7804140d009068c
  | 3, 2 => 0xfffffffffffff525a36ea4b35ffffffffffffff8004010025883fffffffffffffd4160c9a80c467ffffffffffffea0b064c000200ffaffd7ff3ffcffafff9ffcffe00000000000007ffbfefffff7fffff6ebffff59fffdff7ffffbfe05e01f035806e05e00fc0d600f
  | 3, 3 => 0xafa80057f1400afa50115fc4a07e87f83f29fe47e87fc0fca7fc2bebd755fffafebebf3e57fff9fffffffffffffe0010040000200ffffffd7f3ebcfffffff5fcfe60003fe80015fe00057f40005af0001ffe000aaf0002bfb8002d180000000000000534a020a68140
  | 3, 4 => 0x22a24d11e0abc020a0680483467e85703f28fe47e87980fca3fc2bebd755fcfaf2bebf3e56d3f81fff000fffa801ffea023ffe940fd0ff07e53fc8fd0ff81f94ff87fffffdcf75fffffffff73ddefffffffffffffffffffec7ffffe15f5ebaafe7d795f5f9f0041200
  | 3, 5 => 0xd655baeb2f967f6f6fdfefbedf94d5228a6834c14d681829a0d01cbcbbee7b2ffdcbf8dfb9ecf7ea0a1455018286a0a060d406033d6f5bfebaf977d6f2fffaebe5f81280540960138128027025803f5956ebacbe59f5940006b2d001ffffffafe7d79acb5fde191e8c
  | 3, 6 => 0xfffffffffffffafafcf80209007ffc003ffea007ffa98bfffa5cffffffffffffffffffffffff681ffffffffffffffffffff5d7ebf0002450000bff000802000035fffffffffffffffe87fd0fca7fc3ffffffffffffc0020080000401ffffff29a4d31ffffffca69340
  | 3, 7 => 0xffaffd7ff3ffcffafff9ffcffe7fffffffffffffe87fd0fca7fc3ffebbffff5043fffcdffffd281fa1fe0fca7f91fa1ff03f29ff0afaf5d57f3ebcafafcf95fcfe628285154000a0282818350000c3fffd75ffffaf3596b3a6b2fd18a4a15552592cea4a469d4964bf
  | 3, 8 => 0xfff8a2fffd543fff5317fff4b9fffffffffffffc684e508c269035956ebacbe59f594bf3eb2f97ffffffffffffff0811942101a00fffffffffffffffff37ffff7ff80000014060a1800000050180cdcbcbbee7b2ffd4160c9a80c4661210000820800534a020a68140
  | 3, 9 => 0xfffffffffffffad0fca1594fe0005002804000800500180100003fffffffffffff596bfbeb2fd7fffffffffffffffffffffffffff72f2efb9ecbff72fe37ee7b3dffffc003ffea007ffa808fffa502bebd755fcfaf2bebf3e57f3f99ffffffffffffe0010041406233
  | 3, 10 => 0x7ffc557ffeeb3fffb9affffb7fca6a9145341a60a6b40c14d0681fffffffffffff1a1394000120002f00f81a003402f007e0680060000003fbeff78000000aee3f32bffd7e0208042bfff3f8082000000000fefbfde0000003fbefff
  | 3, 11 => 0x7ff8002bff000ace8000b467ffc017ffea01fffa80bfffa50ffebff5ffcfff3582bfa6b23d79fffffffda7fb1acb5fdf501eb0fffa4d7ffdebcffff079fff7e647fe8fe3dfa1bc7f8e7f8f7e13fffffff5fcfaf3596bfb80024000000008e7a84e000000239e84f
  | 3, 12 => 0xf6f7ffb9eebffd65afee0009000000002308a0000000008c22103fffffffffffffffffffffffffffff000fffa801ffea023ffe94072f2efb9ecbff00080200001000000003fbeff78000000fefbffc0000000000003fe9ff67ff3bf801400a01000200140060040000
  | 3, 13 => 0xffffffb9eebfffffd030e7b1807ffff83ffffe47ffffc8fffffc3fffffe0208043ffffff80820015e1eb0aee7d595e1f992bb9fccfd5ff2fe53fc8fd5ff87f94ff87ffd77fffefffeb2d1b7d65bafd400280a0005014000c02800061babb65dc3ea87baa3f0f70f873
  | 3, 14 => 0x5002800c00300500060030018000002b28b440000000aca2d02bebd415fcfa22bebf2457f3f81ffffff035c06fffffffc0d700ffffffffffffff025806e04b107fffffffffffff8004010d65bafebebd750e8e0d2bebf3e43a3919ffffffffffffe0010040000200
  | 3, 15 => 0xfff7fdffffefffffffffffffffb97f1bf73d9efffffffffffffff7567e9ee1f4e75f5a30afe78495f4f9b2bf9dcc5050a2800000050503060000007b7bfffdf7dffea057d0d407ac2bebd755fcfaf00020080000401ffffff73dd7ffffffffdcf77bf
  | 4, 0 => 0xfffffffffffff0008ca00009007e87f83f29fe47e87fc0fca7fc3fffffe0208043ffffff8082001ffffff01042a7ffffffc041033fd0ff07e53fc8fd5ff87f97ff9fffffffffffff800419300008cc00000004b009c000000012c01e0000000000000454c0b08f058c
  | 4, 1 => 0xfffffffffffff00080211845207ffc057ffea13fffa82ffffa53ca6a9144300a60a6b40c10c0601acab75d65f2cfaca5f9f597cbf72f2efb9ecbff020a0680483467fffffc0410087ffffff511c0ce343441184d0023407204613080e545da73c17f8e55c6f1cf07bc
  | 4, 2 => 0x145068800000005141a000000000000003cfa98b79b85ce343441184d002b6972456d32800000000000000000599000148cffaffd57f3ebcffafff95fcfe6397977dcf65ffa8051905001ac2343441184d0023407204613081ffffffffffffffffa063ffeb40
  | 4, 3 => 0xfd0ff07e53fc8fd0ff81f94ff87fffffc0410087ffffff0104002bfe0015ff5002bfd40457fd281fa1fe0fca7f91fa1ff03f29ff0000000012c027000000004b007b97977dcf65ffb97f1bf73d9efebebd755fcfaf2bebf3e57f3f995ffebfafffd7f5fff9febfffcf
  | 4, 4 => 0xfffffffffffff000802000010057d4002bf8a0057d2808afe2503ffffffffffffd4160c9a80c4660000000000001ffeffbff69df0afaf5d57f3ebc22ae0784783c67fffa83ffff447fffe48fffff03f57fcbf97ff2ff57fe1fe5ffe6000000f6db7de0000003db6fbf
  | 4, 5 => 0xfff8007ffd400fff735ffff6ffb97977dcf65ffb97f1bf73d9efc0000000000000000000000000005e01f035806e05e00fc0d600f52f0afa9ac97752f237ea6b25ffe87f83f29fe47e87fc0aca7f03fffffe06b80dfffffff81ae01e05e01f010002005e00fc040000
  | 4, 6 => 0xfffffffffffffffffcf9ffffe6397977dcf65ffb97f1bf73d9efc0bc03e06b00dc0bc01f81ac01ffa1fe0fcbff97fa1ff03f2fff3fd0ff07e53fc8fd0ff81f94ff800000000000007b7b7eff7df6fffffffffffffffffffffffffffee5e5df73d97fea4b46dd4966bf
  | 4, 7 => 0xffffffffffffffffffb1fffff857d7aeabf9f5e57d7e7cafe7f32bebd755fcfaf2bebf3e57f3f99ff5ffaffe7ff9a815f43501eb00000007f7deac0000001fdf7e657d7aeabf9f5e57d7e7cafe7f33f43fc1594fa23f43fe05653f800000000000001ffef9b3fffdcc
  | 4, 8 => 0xfffffffbefbfffffffffefbfdffb7bffdcf75fffb7f7ff73ddeffd95febedbefbfd97bf3fb6ff7e00048a00005300010040000200fd0ff07e53fc8fd0ff81f94ff8397977c0d601bb97f1bf035803c0bc03e06b00dc0a801e01a0019fffffffffffffacb5fdf597ebf
  | 4, 9 => 0xffffffffffffffffffffffffff8000001cb65f7800000072d9effdbdfffefbefffdbfbfffbeff7fffffffffffffe05f00fc0d620fff5ffafe53fc8ff5ffcff94ff800000000000004680e408c26103ffffff5fcfaf3ffffffd7f3f99fffff5fffffdffffffbfffffff
  | 4, 10 => 0xfffff07fff400fffff91fffca07fffffffffffffffffffffffffff43fc1f94ff21c038c03840f600001450000286000060c00003372f2efb9ecbff700e320e103d80000000000000282818350180cdcbcb80e7b2f21cbf8c439ecf61fa1fe0fca7f91fa1ff00001200
  | 4, 11 => 0xffffffffffffffffffffffffffff87fc3fb9ff67f87fe4fee7ff00000000002fbc0000000000d7fffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000fefb7fc8289144300a6082b00c10c0601ffffffffe7ff9fffffffff9ffc
  | 4, 12 => 0xf8000037000006e000007b97977c8f055e397f1bf23c1e33d01fc1e90ef23d03be07a43f61ffffffffffaefffffffffffdffffffffffffffffffffffffffffffffffffffffffe87fd00004803fffffffffffffffffffd7f3f99fffffffffffffffffffff69ff0
  | 4, 13 => 0xfffffffffffffffffffee7bbdfb97977dcf65ffb97f1bf0100803fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe883fffa007ffae48fffe500a6a9140200040a6b40c0080001ffffffffffffffffffffffffff
  | 4, 14 => 0x290a401450688290d0005141a07ffffebfffffe7fffffcffffff3f43fc1a80e503f43fe06a03961fffffffffffb1ffffffffffff0fffd187fffc24fff7cd9fffee67b7bfffdf7dfffb7f7fff7dfeffffffffffffffffffffffffffffffffffd5072a1fffffff541cb0
  | 4, 15 => 0x7e51fc80000001f947f87fffffffffffffffffffffffffdcbc934e7b2af1cbf81e39ecf19fffb60ffffa81ffeff23fffdf0f6f7ffebaf977f6fefffaebe5ffffffffffffffb8071907081ec000000000000000bc01781ac01fffffffffffffee5fc6fc040200
  | 5, 0 => 0xffffffffffffffffffffffffffffffffc8f155e7ffffff23c5e33ffffffffffffc8ab81e11e0f19febff5d65f2cffebff9f597cbfffffffffffffffffffffffffff8000003596cb38000000d65b2ffffffffffffffffebffe7ff3ff8e5e5df73d97fe455c0f08f078c
  | 5, 1 => 0xfd0db07e53d40fd07f81f94ef8397977dcf6008397f1bf73d8403ffffffffffaf3fffffffffff99ffffff8747069ffffffe1d1c8c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x78e1c000000007800c00000000007000001f0000000000007000c0c1866390374c0f84e98e472bffe000fff8001ffe0003ffe000078e1c0000000078f8f80000000007000001f000007c000007f031906698c2e48b1901b1630b8546060c331c81ba6060000c72000
  | 0, 1 => 0x7800003f001c07800000fc00067e7cf338df9167e0f62ce371abffc187fff0377ffc0007ffc000737ccb39e8dba737f274e7a3d5ffffe18000000fffff000000007c00303e000607c00000f8000001e38700fcf8f01e3e3e03f3f986f60c337e81ba0f000001f8000
  | 0, 2 => 0xf87ffffc0ffe3f87fffff03fffffffffc0000007ffffff0000003e03801f00f803e03e007c03f800fe03f07f807e0fe01fc1fe00ffffe1c0000000ffff8f80000007ff830fffe06effff09dfff8e54c0c1866390374c0c00018e4001f01fc0f807f81f01fe03e01ff0
  | 0, 3 => 0xfff0007ffc01cfff0001fff000000000007000e000701c01c0e13ffc1860000003ffc0000000001f01fc0f800181f01fe03e00000fff061fffc0ddfff0001fff0007c07f00001f007c07f800007f001800600c0e0801800300303811f0e3c7ffffffff0e0e0fffffff
  | 0, 4 => 0xf80e607c03ec0f80f801f00fe003c70e000000003c7c7c0000000c03980600fb00c03e401803fa1ffe3fffff83ffffe0fffffe03f000e000003e00000f838000fe0181830cc7206e80000000000003d9c7ee0000003d9f9ff800000000000000000000000000000000
  | 0, 5 => 0xc6419a0000000c6406c4000000181830c000000181f09d0000000003e78000fc88003fff8003fffffe0c307e0039ffe00001f800007801803f001c07800c00fc00003c70e01f800e03c7c7c07e00031f00018fe00731f000063f8001ffe000fff8039ffe0003ffe000
  | 0, 6 => 0xff8ffc0000000ff8fff80000007fff3ec0000007fffc7c000000319066800000031901b10000001ffffffffffffe0000000000000078e0003f3e1c078f8000fcfe00000003ffffff8000000ffffffffe0181ffc0373fe00007ff00000f000007e00380f000001f8000
  | 0, 7 => 0xffffff83f3e3cffffffe0fcfe663e7cf000000063e7f7e0000000c0c1860000000c0f84e80000006f7cfb00000006f7f3f4000000fff061fc000c0fff0001f000007c07f000000007c07f8000000001e3870000f8001e3e3e0003f8000000001c00380000000070000
  | 0, 8 => 0xc1b185e0f791dc1b063b83de12ffffffcc7206ee32036200000001e00000fc00001e000003f00000f1c3807e7c780c00180181c08000e0000e3e1c000f838038fe21800300c0006018070803000e40003ffe000fffc003fff8003fffffffff31c81ba0000000000000
  | 0, 9 => 0xc001806003900c000601800e107fffffffffffffff8000fff8003ffc187f390377ffc0007c000000c003000000000c00180000000f80fe00000000f80ff3800000063e00031fc00063e0000c7f0003fe3ff1f00ff0000000000000000f1c3807e7c780f000001f8000
  | 0, 10 => 0xfff00003f0000fff00000fc0007fffffc1f9f1e000000000000001e38700fcf8f01e003003f38100000000000001fffffffffffffcfcf9e0000000cfcfefc0000007ffffffffffffe320362c6170abd9c7efefbe7fc0000000000001fc9ff4fe17fc5fc9ff8bf85ffa
  | 0, 11 => 0x30306198e40dd000000000000003c70e01f9f1e03c7c7c07e7f300000000000000003fff8003fffffe3f70000001ffe0d88000000078e1c03f3e3c00000000000000007000001f000007c000007f03ffffff8c2e48bffffffe30b8540f000007e00380f1c0701f8384
  | 0, 12 => 0xf83fe1fce7fdd00000000000007c07f001fe01ffc07f8007f803fe1c78ff03070fe1ffcffc0c7efff03f8ffe03f9ff00ff3ff803c000f9e0003f220001ec4000e3567e7cf338df9167e7fffce37ffffffffe6000303ffffff9800721f06000f9c8001f060003e72000
  | 0, 13 => 0xc7cf9e63fbf3ec7c00018fe0007ffffffe01fe07fffffff807fc3e1c78ff03070fe1c1c1fc0c067ffe000f800001ffe0003e00000f871e3fc0c1c3f87fffff03ffffff8f1fffe0e1fff8383fff80cc1e000000000001e000000000018f9f3cc7f7e7c0000000000000
  | 0, 14 => 0xc6419a0000000c64e6fc0000007c3ff1fe07fe1fc3ff83f81ffcf20fe07939fc7720c78ee4e78cbece3f7f7df3ffece0d8bdf7c2affffff8000000fffff000000007c07f03e01fe07c00000f800003ffffffffffffc1800300303811ffe000fff80000f000001f8000
  | 0, 15 => 0xf83061fce40ddf830001f390001818000c7200e181800031c80001800600f8e0f018383e03e3f19908304c9d023d909cc7b2743a6000f9e0003f22000fffe000fff83c00c01f9c1e03c006007e7023fe3ff1ffcfff3fe00007ff00006000c031c01b8601c270c70394
  | 1, 0 => 0xe001c000000000000003c70e000000003c7c7c0000000003800000f800003e000003f818f9f3cc7f7e7d8c80d8b185c2af871e3fc0c1c3f9fff3ff3f1fb9be03f0d8c0711be70e23630e6be03f81f000003e03fc07c00001ffe000fff8001ffe0003ffe000
  | 1, 1 => 0xf83fe18000000f83ff3a0000007ffffffffffffe7e0f62ce371a80000000000000c0f84e98e472bffe3c7fff83bfffe0e0fffe033c64f9a630bf22c64fec58c2ff50000000001c00000000000070001800600c0e0801800300303811f0e3c7fff83fff0e0e0fffe03f
  | 1, 2 => 0x30300018e401c30300006390000000000001c0000000000007000de39f00000000de3e7e0000001ffe0c337e81bbffe00001f8000fff061fffc0dd00000000000007ffffffe060e1ffffffff8180cf213e79902fc8be1fffffc0fffe0f1c3807e7c780f031801f9c48
  | 1, 3 => 0xfffffffc03fc000000000000007c1ff0fe01fe07c1ff9df807fc33f3e799c6fc8b3f3fffe71bfffffffff0000001ffffffc000000ffcffe0000000ffcfffc00000003c70e3e060e183c7c7cf8180cffffffe6390377ffffff98e472bff1ff8ffe7ff9ff1fff3ff9ffc
  | 1, 4 => 0x1cdfc9d39e8f54dec0006fd0000dec0001bf4001ffffffffffffe0000000001c00007e03800fe03007f806003fe1fff8fdfffe06efff8362fff8003003e01800fc03003f806003fc00f003007e00000f001801f8000
  | 1, 5 => 0xc7cf9e63fbf3ec7c06c58fee150007000001f000007c1c0007f03fffffe0000003ffc1b100000006060c3ce37e44607c27738dc6a00000000e001c000e0380381c26000c03001c806000300c007080c001806000300c038401800721ff1ff8ffe7ff80000000000000
  | 1, 6 => 0xf83fe1fce7fddf83ff3bf39ffafc07f03e01fe07c07f80f807fc01e387000000001e3e3e00007000f1c3807e7c780f1f0001f9fc006001803e383c06000c00c0e047ff830fffe06efff8000fff8003fe0001ffc0003fe00007ff000060600031c80006060000c72000
  | 1, 7 => 0xffffe1fffffddfffff01fffff803c70e000000003c7c7c0000e03ffc1fffff03ffffc0007ffc001f06000f800001f060003e00000f80fe07c03fc0000f800000fe07ff8fffffe0fffff83e3fff80ffffc187fff0377ffc040fffc022737ccb39e8dba0000000000000
  | 1, 8 => 0xffffffffffffffff06c5fffe151818000c72000181800031c8003fffffe0fcf8f3ffc00003f0001ffe3f7ffff3ffffe0d8bfffc2ac640006308000c6400018c20007ffffffe01fe07ff8000f800000003870000f8f0003e3e0003f99f003c0f807381f000c03e01c20
  | 1, 9 => 0x37be7d9bf7efd00000000000007ff830fffe06efff8000fff8000003800000f800003e000003f818f1f3800000018f1fdf0000000fffffffffc000ffffffffff00003000c0000000030707c0000000dec1866fd03741e000003f0001efe0c3f7f81bb8f800031fc000
  | 1, 10 => 0x378e7c18000c0378f9f86001c87ffffffffe06effffffffff8003fffffff000303fffffffc00001ffe3c7fff83bfffe0003ffe000078e1c03f3e3c0000000000e0000070e0001f100007c7c0007f301e00700fc00f01e003e03f00180f1c3807e7c780f001801f8000
  | 1, 11 => 0xffffff8000000fff00000000007c07f03e01fe07c07f80f800000def9f66fdfbf4defe7e9bf7fbbfffc38ffffc79ffff1f3ffffccfff19a7ffc000fff06c5fff00000000001f9f1e000000007e7f301e387000000001e3e3e0000001fffffffe3ffc7ffe3f8ff8fc7b
  | 1, 12 => 0x37b0619bf40dd37b00006fd0001f183ccf83c709f180e13e0f067ffffff8c20003ffffffe308001ffffffffffffe0000000000000fffffffffffffc000601800e1003c70e01f9f1e03c0c6006271200038000000000003e0e00000000f1c380007c000000000000000
  | 1, 13 => 0xf83fe198e40ddf83ff3a6391ca9c1830fffffff9c18081ffffffc00000003800700000000000001f01fc0f807f81f000c03e01c20f83fe1fc03fc000000000000001bdf3ecd8bf709bd8ce1362f167fe0001f000003fe00007c000000f1c3800000000f1f1f0000000
  | 1, 14 => 0x7003fffffff0070007ffffffe320cd0e7a36ee32036239e8f57e03f806000303e03fc01800720131c080820c001303000208040fff0007ffc000c7c00018fe00063e7cf31fdf9f63e7f7ec7f7fb81fc07ffff07fc1fc03ffffc07e6f7cfb31c81ba0000000000000
  | 1, 15 => 0xffffff8000000078f8f80000007ff80000000007ff80000000000000000038007000000000e0001ece3f7f7df3ffecfcfffdf7fbfffffff8003e000000000000000000000000000003c7c7c07e7f301e38700fcf8f01e000003f3800001c000007c000000000000000
  | 2, 0 => 0xfffe7dffffefdffff8f9ffffe67fff0e3ffff1e00000000000000c0f986639fb7400000000000018c8334c7d727d8c9cdfb1f5faeffffff8000000ffff8f800000003c70e01f9f1e03c7c7c07e0000c0c1866000300c0f84e9800721ffffff0000001ecfcffc000000
  | 2, 1 => 0xf80fe07c03fc0f80f801f00fe07ff830fffe06efff8000fff8003d9c7efefbe7ff1901b1630b855ff60c3ffe81bbff00003ff8000fff0007ffc01cfff0001fff0007ff8003ffe00e7ff8000fff8003fffffe00000031901b100000006060c331c81ba607c274000000
  | 2, 2 => 0xfff0607ffc0c0fffe101fff1c863f8cfc00000063f837f00000001e38700fcf8f01800300000001ffffffffffffff0e0e0fe06033c7c19a03f0000c7c06c40fc0007fff0e3ffff1e7ff8000fff8000c0f986639fb74c0fe4e98e7faa0000000000000001c000000380
  | 2, 3 => 0xcfcf9e671bf22cfc1ec59c6e356320cd3185c916320362c6170a8c0c186639037400380e00e0709fffffffffffffffe0e0fffe033c7cf9e630b922c7cfefd8c2e1503c00001f800003c000007e0000e0c1867010304e0c0409c04023fffffffffffff9003c03201c60
  | 2, 4 => 0xc80f806403f00c80fe01900ff003ff0fc1fff1f83ffc7f07fff3c1e38700fc00001e3e3e03f0001ffffff3008183ffffffcc0201130306198e40dd00000000000007fffffc001f007ffffff0007f001e38700fcf8001e3e3e03f3f81fffffffffffff9f83d8b38dc6a
  | 2, 5 => 0x39be659cf46dd39b000073d0007ff8003ffe01ffff8000fff803c1fc7fe0ff07fc1fc1ff83fc07fffe304fff8205ffe0c0bffe022fe71fbff0f9e3fe707c7fc3e1de020c130040816020302c01008bfffffffffffffffc1b17ffc001f01fc7f807f87f01fe0fe01ff3
  | 2, 6 => 0xc841826408102c8406059020117ff8003ffe0007fffc7cfffff333f3e799fefcfb3f07b1671b8d46060c33000180607c274c00390c78f9c63f3f3cc78fef98fcff600070000000000007c0000000000000000000003ffffff83f3f99ffe3c7fff8001ffe0e0fffe000
  | 2, 7 => 0xfff8003fc0000fffe000ff86320cd3185c9163e7f7ec7f7fb8003ffe000fffc003fff8003ffffffffffffffffffe3d8bfffc6afffffffffffffc6406c400000000000000000001cdfc9dffffffffff871fff0003fffe3e7ffc000000000c7f7e7c00000031fdfee
  | 2, 8 => 0x303e618000000303f93a0000007807f03c01fe07807f80f007fc0d8c1e66f9e3f418003003038118c8334ce37e458c80d8b38dc6affffffe008102fffffff80201100000000000001fffcff3ff8f7fffc7fffc7078fffc1f1ff1c077fffc38ffffc79ffe0183fffc08
  | 2, 9 => 0x30306198e40dd303010260100883ff0fc1fff1f80000000000000def9f66fdfbf4dec0001bf40000f1c0007e7c380f1f0701f9fc4fffffffffffff0981800104020000000000000063e7f7ec7f7fbbfffffe1041803ffffff8410080131c080820c001303000208040
  | 2, 10 => 0xcff19fe7fc13fcff06ff9ff0179bf83fcdfe07f800000000000001fc0700ff00f01fc03e03fc019f01cc0f807d81f01f203e01fd0000fe18003fdd000ff3a000ffafffffffffffff981f09d31c8e54c0f986000f800c0fe4e8003f80601cc00007c00601f200001fc0
  | 2, 11 => 0xf9e0003f3e000fefc000ff77fffcf3ffff9f7ff8362ffff0abffc781fff0703ffc1c07ffc0600fe03f07f807fffe0fffffe03f078e1c03f3e3c000f800000fe07c38f1fe060e1fc38383f8180cfffc001fff070fffc0007ffc0660f1c3801c00380f1f1f0070384
  | 2, 12 => 0xfffffffffffff078f8f80fcfe67ffffffffffffff383e3fe1f0efe0ff87f01ff07e0ffc0fc07fe3ffffffffffffe00e000c006003f671fbfbef9fff670001efb0007fffffffffffffc00380f8000c000078e000070c003fff8003ffffffccbfff8dbbffe0003ffe000
  | 2, 13 => 0xffffffffffffff67e7ffefbfdf800000000000000c7c1c01e0f13fffffe0000003ffffff8000701ffffffffffffe0f001801f9c08ffffffffffffffff00c1fffe0400073ec001f7e8007cfd0007f77e03f81f00f803e03fc07c03f81fffffff800381fffffffe00030
  | 2, 14 => 0xffffff800c003ffffffe003001e7e7cf33fdf9f000000000000001f00780fe00f81f003f03f801df01fc0c007e01f01fe03001fe0ffffffffffffffff0001fff0007ffffffffffffff27fe2fe17febe03f81f00ff030001806003840031c0801e0c38031f0700783c4
  | 2, 15 => 0xe1c0003e3c00000000000007ff80f3ffe0117ff8062fff80280000000000003fff84efffc72bff1ff8f807f81ff1fff3e01ff0ffffff98000c000000000000007ffffff38df917ffffffce371ab3f3e7800000033f07b10000001ffe304fff8205ffe0c0bffe022
  | 3, 0 => 0xfff01ffffc03ffff00fffff007ffe7ff3f8dff17fe7fe2fe37feb203e01900fc0320078064038c00c1c3007c7c780c1f1f01f1fccffffff9c040c1ffffffe7010088000000000000181f09d31c8e57fffffff000303fffffffc007219c8334ce172459c80d8b385c2a
  | 3, 1 => 0xffffffe6391ca8000003ff9ffe0000000ffe7ff0000000000000000384e800072a0f1c3801c7c380f1f1f0071fc4fffffffffffffffffffe0000007c18f0fe020e0fc18381f8080c40000000000003ffffffffffffe0f1c3807e7c780000000000000
  | 3, 2 => 0x78e1c03f3e3c00000000000007ffffffffffff800000007f803fffffffffffffcc0c0409804023ffffffffffffff0e0e0c000000378e7c1bf3efc378f9f86fcfee00000000000007c1ff9df9cffd7ffc669fffe48bffc1b17fff8540f603b07e807a0f601f41fa00d
  | 3, 3 => 0xe000000000000380007c07f03e01fe06007f00c007f801e38700fff8fc1e3e3e03fff9ffffffffffffff9080c0b204022c7cf9e03f3e3cc7cfefc0fcfe60007fe0001ffe0007ffc0007ff0003ffe000f8f0003fff8003f987060c33808182737f274e7a3d5
  | 3, 4 => 0xe001c00000000000007c00303e000607c07080f800e401e38700fcf8f01e3e3e0003f81ffe0c3fff8183ffe0207ffe011f801e07c039c0f80e701f00fd87fffffcc000607ffffff3000e43fffffffffffffffc1807fff8400f1c3807e7c780f1f1f0000000
  | 3, 5 => 0xc6419a630b922f67e7ffefbfdf9c1f30ce7236e9c1fc9d39c8f57e1c78ff3b077fe1f9cffcec76e6060c330081826060204c02011c7f19fe3ff93fc7f06ff8ffe1783200d01840110320062061002b1906698c2e48b1900006308001ffffff07e7c798c80d88181c08
  | 3, 6 => 0xfffffffffffff078f8f80000007ff8003ffe0007ff8383fff80cfffffffffffffffffffffffc001ffffffffffffffffffff185c2a000e658003fff000f93a000fffffffffffffffffc00300f8070801e38700fcf8f00000000000001ffffff3800d81ffffffce003d0
  | 3, 7 => 0xf80fe07ce3fdcf80ff39f38ffa7fffffffffffffc07f80f807fc3ffc187fff0003fff84efffc001f01f00f807e01f01fc03e01fe007801803f383c078e0f80fcfc67c38f1fe000e07c38383f8000c3fff871ffff8f3190030630b811f0e3c7f818387f0e0e0fe06033
  | 3, 8 => 0xfff061fffc0c1fff0103fff008fffffffffffff83c0c6006271231906698c2e48b193fffe30bffffffffffffffff8c80d8b185c2affffffffffffffffe13bfff1ca8000003e060e18000000f8180cfe1c78ff3b077fe1c1c1fc0c066131c080820c00737f274e7a3d5
  | 3, 9 => 0xfffffffffffff000f800000fe000d802c07a00e80d801d01e8014def9f66fdfbf41800300303811f07fc3f807f81f07fe77e01ff030300018e401c303e0386391c203c00001f800003c000007e00033f3e799fefcfb3f3fbf67fbfddffffffffffffe0000003e06033
  | 3, 10 => 0xf93a0001ea83c00001f800003c000007e0000c6f99663d1b74c6fe4e98f47abfffffffffffff9f83d8800000007f01f83f003c07f00fe0fc0060000003ffffff800000007e7f301ff87e00000001ffe3f800000000000037efdfa0000000dfbfdd
  | 3, 11 => 0xfff8003fff000f8f8000fe67ff801fffe001fff8003fff800ffe3ff1ffcfff31801b06303851fffffff807f818c80d8b001c20fff0007ffc01cfffe039fff1c267ffcff3fff9fe7f8f7fcfff1bf1f3e780fcf8f31901b10000000000000cfffe7e00000033ffc6f
  | 3, 12 => 0xf671fb98e40ddc6406c4000000000000338df910000000ce371abff3ff9ffefffbff3fff7ffbffdffe000fff8001ffff277ffe3d5f871e3fcec1df00000000000000000003e73fee8000000f9cffd40000000000003fe3ffe7ff3ff80fe03f07f807e0fe01fc1fe00f
  | 3, 13 => 0xffffff98e40ddfff00006390007ffff03ffffe07ffff80fffffc3ffffff902040bffffffe4080440c1c300607c400c1f180181fc8f87fe3fc03fc0f87ff07f00ff87ff830fffe06ee320000c610003e00781f000703e001c07c00061fffffffe3ffc7ffe3f8ff8fc7b
  | 3, 14 => 0x7003800c00300700060030018000003ffffff8000000ffffffc1e38000fcf8001e3e0003f3f81ffffff0610045ffffffc18400afffffffffffff06400c40c20057ffffffffffff8000000c6170a81e38700c0e0801e3e3e0303811ffffffffffffe0f8018818c00a
  | 3, 15 => 0x37bf9fa6fdfeefffffffffffff981800031c8003fffffffffffffffc7f1ff1f8f60f003007e70400f001801f9c08f871e38000000f8707060000007818f0fc73ceee000300c007080003800038f87000000000000006f7cfb31c81ba6f7f3f4c72395
  | 4, 0 => 0xfffffffffffff0001ec4000e357c07f03e000607c07f80f800e43fffffe00000031f3fbf0000001ffffff0000387ffffffc000033f80fe07c03fc0f87ff07f03ff9fffffffffffff800038300000cc1f00780ff00fc1f003103fc01e0000000000000001c070070384
  | 4, 1 => 0xfffffffffffff00000019c6e357ff80d3ffe0117ff8062fff8028e6f9966390374e6fe4e98e472b8f833cc6372458f80d8b18dc2a30306198e40dd00000000000007fffffc0000007fffffff8180cc1e38700c4f8801e063003138906000c031c01b8601c270c70394
  | 4, 2 => 0x1cf46dd000000073d1ea80000000000007cfff9ff9f8fdf3f3e799c6fc8bffffffffffffe0000000000000001f1f0001fccff8ffc03f3e3cff8fff80fcfe6181830cc7206e800000000000031f3e798c6fc8b1f07b1631b8d5f07fc3f9cffbbf060003e72000
  | 4, 3 => 0xf80fe01803ec0f80ff00600fe87fffffc18c0117ffffff06300281fc0000ff00001fc00003fc001f01fc0f807f80601f200c01fd000000003fc03f00000000ff0079c1830ce7206e9c1f09d39c8e541e38700c0f8801e3e3e0303f900f9c3c07f7c7c0f9f1f81fdfce
  | 4, 4 => 0xfffffffffffff3830102701008e7e00033fc00067e0000cff0003fffffffffffff01018160080440000000000001fffffffe01ff0078e1c03f3e3c000e0380381c27fff003ffff007fffc00fffff03e13f89f02ff0be13fc17c0bfe4000000f7df3fe0000003df7fbf
  | 4, 5 => 0xfff0007ffc000fffe13bfff1ca981830c07000e181f09d01c0e101f00780c600881f003103180147fe0ff3ff81fe7fe03fcffe01f07f01f83fc03f07f00fe0ff007fc07f03e01fe07c07f800007f03fffffe0ff00ffffffff83fc01e0fe03f00000000fe01fc000000
  | 4, 6 => 0xfffffffffffffffff8f9ffffe61bf83fcdfe07f9bff0ff37f8e7c00c006039007400c00e80e400bf01fc0f81ff87f01fe03e07ff3f83fe1fc07fc1f83ff03f01ff880000000000007b3f3fff7dfefffffffffffffff1f3fbf63fbfdc00000001c00380000000000000
  | 4, 7 => 0xffffffffffffffffff01fffff803c70e01f9f1e0007c1c01c7f101f38780fef8f81f3e3f03fbf9d8f1f38c7e7e798000c03001c200000007fffe3c0000001ffffe603c70e01f800e03c7c7c07e0e13003e00000f803003f800003f800000000000001ffff1f3ffffcc
  | 4, 8 => 0xfffffffbef9fffffffffefbfdffb38fdcc7206efb3f3ff31c8e57d907e9ec2e78bd939f17b0bf74001ccb0000dba001f2740003d5f84fe27c0bfc2f84ff05f02ff91bf83fc1fe01f9bff0ff07f803c1fc07e0ff00fc1e003e03f0019f07fc3f9cffbb8000c03001c20
  | 4, 9 => 0xffffe1fffffddfffff3bfffffa8000000c7206e800000031c8e54d8c1e66f9e3f4d8f87e9be7f3bffffffffffffe0fe01fc1fe00ffe4ffa7c03fc0fe4ffc5f00ff8000000000000067e0f62ce371a8def9f60fcf8f0defe7e83f3f99fffff4fffffc5fffff8bfffffa
  | 4, 10 => 0xffffe07ffc000fffff01fff0007f3ffdfff7fffff3ffffffdffffe03f81f00ff00c0384018007200003c700003860000e0c00003330306198e40dd300e1006001c800000000000007c38383f8180ccc0c1806390300c0f84018e4721f01fc0f807f81f01fe00000000
  | 4, 11 => 0xf7fffffbffffff7fffffefffffff07fc3f81ff07f07fe0fe07fe0000000000fffc0000000003fffffffffffffffe6f7f3f4dfbfddffffffff0bfe2ffffffffc2ffd00000000000000000000ffffffcc0c1866390374c0f84e98e472bffffffffe7ff9fffffffff9ffc
  | 4, 12 => 0x1f800003f00000fe000007981830c07000e181f09d01c0e13c00781e00e703c039c07803f61ffffffffff245ffffffffffc2afffffffffc0ddffffffffff1caffffffffffffffc07f800000003fffffffffffffffffff83f3f99ffffffffffffffffffffe01ff0
  | 4, 13 => 0xfffffffffffffffffffe6391ca981830cc7206e981f09d0000003fffffff39ff77fffffffce7febffffff37efdfbffffffcdfbfddffffffffffffff83ff3bf39ffaffffcf3ffff917ff8f62ffff1a8e6f9960000000e6fe4e8000001ffff3cffffe7dffffdfbffffee
  | 4, 14 => 0x380e601c006c0380f9007001e87ffffe3fffffe7fffffcffffff3e03f81800e403e03fc06003841fffffffffff81ffffffffffff0fff0187fff820fff00c1fffe047818f0fc73ceef81f39df1cfed7fff9f7ffffbf7fffe7efffffbbffffffc007201fffffff001c20
  | 4, 15 => 0x7c03fc00000001f00ff87ff8fdffffcffffff3ffffffefcc0c0006390070c0f80e18e4709ffe300ffff201ffe0c03fffc20f671fbe30b922f67e7ff8c2e157ffffffffffff98070803000e4000000000000001fc03f83fc01fffffffffffffe607c274000000
  | 5, 0 => 0xffbffdfff7ffdffbfffbffdffeffffffc07000e7ffffff01c0e13ffffffffffffc00380e00e0709fc9ff4c617245fc9ff8b185c2affffffe3fbf3efffffff8feff70000003185c910000000c6170abffffffffffffffe3ffe7ff3ff86060c331c81ba001c070070384
  | 5, 1 => 0xf801807c03900f800601f00e10181830cc72000181f09d31c8003ffffffffff8f3fffffffffff99ffffff0607041ffffffc181c08
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 652 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 652 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 652 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 652 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 109
  | 7 => 718
  | 8 => 530
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x9a82c9f895c96262907088758e57214b8e4ababc8ab53169898dd61a834ac6878217a9d681e4f31b7fa8cad17a12a93f745b6f7671fb1f466d19d0c06b0d303d67a5568567925b7363087dae5a9b34e557f7612756f9392f53a2eea65397152b530eba46503d76d24f5f0e344d9827f34651df8b45f8bd4a439f99a241b55665400d39263c58fd053c4241a637e1ea7f374ea220336c3b5931ddcb2e2dbb13be2cb84c4c1da24de91d70a4b01cdcd0971b5300e019b6cb2c189c633e175da78412e4eed311c60f5111881ca91187dd5b0f4779190f23f5d60dfdc9e40d7ceba90bc099e80909c961088c6e8d0764a5c405cd559c058b9936042c2ab200b5ea50
  | 6, 1 => 0xfd9d9080fd3d8027f6e436e7f3be2d4eefe76838efe18b00eedca126e8d0ded6e87dbfc1e7c43527e79d2dc7e447bcd8d7d07c20d45403d1d326d0a0d26ab654d041724ecfdf29adcfc7053ecec49cddce2232d8cbd41194c9ba3aafc8deb2ddc870cb26c7611707c69ed514c3e3c4c2c3587c12c017eacdbf557c39beed9c25ba351b77b9201a17b91736e5b6b8a328b49a83a8b364c30bb3252f13b29835f8a5db65f9a2c23ae1a1cecdb8a0980b979aa8ea70
  | 7, 0 => 0x1935201219011df918ffb74b18de9818182bcf8317846118175861371720c066169b12751699bfe71673717614a45fff145aa53b1451c209145035bd14445eca13e77ce413a9910b137d159a134569fd133a426f12a9864312413e11120d0f3e11f32e4c118dea88116fd0db0e9f4e2f0e470e660c79b1800c51f0e90b5aefaf0b30cb8d0b1c73410a6e173a09e9875309a77f17098bc15f097e2e0f0891d3ec084799070821f78a0796f16d06f32c2d0630f1ee05b2248e05adbcb60587632c05521b8604c274a20466ec34041a3c2603d14905031f4caa02dd727602d6b59702ca0360023e1c7101f7827101c0a2e7011050de010e201000e34541003a4353
  | 7, 1 => 0x30f8ac8530c1874830be6335305d900f2fe1f3432fc963242f8e8ef52f3605002e8af46c2e615bc42ddb2bc12dd621082d0125432cfff2c22cb9b1a42c59084e2be8b1b12bb7946e2ba14e5f2b7ceedd2ae907422aac78592a2fc90329e9060229e348752983746e297ddec92920c3612763fe5f274327e326041914257a925c24f4c5d324a1ae6b2482285d24193e01232dfb7623283cb82199a33a21944118218ad0ea2111477620d44a15200418631f1e4fe61ebb6f221e9307361e6ce6be1deaf3f31de7cc691d85e8be1d4ba48b1cf51ab41caf01861bde84e51ba8fed21b5275f11b503c711b0b40491abfa9ea1a8af6b41a1f54ee199cc2f1198fbb67
  | 7, 2 => 0x490dfe2a48eba98648a6f855483e998a47cde18847ae6e9e4772ad2b47690df245ec0c4145d018d245569c91452a4b204519501c44904b14446cccf2440b69fa4402079343b84ae543028fb842d7b8eb42890576427382b7421dfd19420c42fc40f555e2406ff8b6404af731402ec0493ffabab13ff10bb73fac57df3f9c28ee3f8247fc3f4eb60b3e06d4c33e02b9c43dab0aa53da1925e3d6d90453d1af3bd3caed3573c5a87423c2ee0bc3b8d9e273aa2bfee390aed18389f56f03812d84c3620ed9c361e1684357fa902352f18a335136af334fd8f94347febe234169700341521d833215d393315346132cf99173299656d32483317323c3d3d31c618b5
  | 7, 3 => 0x6333ab206310ce0162f1fd3a62d92b08629bae8561c56d4a61c4ca0961434f3460af4f7a6075211c605eb2c7601628c45f57bf115d710cf35d514b225d3951df5d1d49095c5f392f5bf075745bc1c96e5b5bdba75acaf7bb5aa9b19959f643b959e12e13589d09ca583e20975783654a577cac465710ed665660ed8c55fb8bd955e5f96d54907275547ddd8e5476faa3529513975281be2b5205269551b27c0b515e431f50833f63506e1bf9506af9c04f794c924f3dc68f4f0792e54efcab694ee9b0574eb5e4364e2db7b74e04f6154d7d53ec4cc8cfa34cb62e664cafc42b4c30b8a94c0a90ec4bd606374b8939094b74e1084aa6d8864a172c4a4935cbf2
  | 7, 4 => 0x7746b30e771bb92a76c4e5a276b9ebd775fc859075f9ddf475ae762f7595b23174f15650744b2fc673d184fe73a42ebe73a361e8736d6e9f73691db5735622a37318b35072e5b64172c6bdec71e3825271be338a6e87f4876e295eb96e21c6c16e1219f96df680d76dc9ac696d80e6b96d009a756cf2899a6cc2687f6cbafb9c6c67dc876c3955c36c1d50d16bf320536b9b75ca6b7f01cc6b3158db6af397156a82043d6a61d7f46a5e80fa695fc0e768f762776831d99e677801c766fb250c66d12c9b6676947a662b2c4165e238a965a3f96a64e7d4c564b7501c6494b5b064347ba2640b0b2163ede77363e9474d63e0daa363c6f9b163bb2857633afe7f
  | 7, 5 => 0x8c768b538c4400d88b5e6f088b4ec28a8b3519de8b313f378ad0161b8abfe65b89e1cbbf887a3a6287ef607b87ed9a8b876841c087501d5187020515867edc2c85c8c0fd85c5752985ad787d84a3647c84a00716848f9194847892e4845c7eec8416769f8415ca218411f0f783b5fb2483a2573183134f62828f970182483f6781da1edc81b5bea88159c9f080b0623380352729800a23d07f962de77f2d085a7eea365f7ee850bf7ebd748f7e0913087d6d98b07d62f7b37cfd474b7ccce03f7c5d75767c55f4947c0430ef7bf0e1537b4e07a07b2880447afae88b7a7d515179f6d084798d9e6578d64f7c78bc5d1578a24d63787226e778273e6277a84a14
  | 7, 6 => 0xa1c4a1e3a1bba7cca1a089eca18251f9a133486ea0d8e4b1a025d6c4a000a7f39fe368189fdf00ec9f9ed0dc9f4d4d3a9e814a4f9e5a14da9e0ff80c9de572829da0e7f29d7d2b439d65f69e9b47c44a9b0997579a9a9c9d9a74c3bf9a6727909a5e93519a5ced4f9a552cae9a1ae87b99a96ef698c4220c983266ba98053683979656a29793882997332a14972a67f695cdc11b95b05fc19571fa2195519d4a95100f3095099b7f93b6f3a193b4f3169333131a933195df9250f5f59227d878913362cd911ab68b9113a2ba90e9361a9058e3418f9538d68f5994338f53e3b98ea6c67d8e40b9f28d9ed34a8d44168d8d1856528cf3e6278ce6d8c18ce45439
  | 7, 7 => 0xb69d1d95b69d0daeb655174ab603ffa9b6038571b5f606e6b5f12616b5c7e7f4b5c738d6b5a4d64fb57cb43bb5422f97b398956eb36ec44cb33ac233b331ec4bb2dc8055b2c888ccb2aa2beab2998481b2754e97b23fc7a6b207ac94b135f105b0f637fbb0a26912b09e25f0b03607c1afe962b7af16551dae7c3ac0ae418a15adc0bf04ad3ce00bac9d4b7eac9d48e6ac5bd2c7ac33f3f6ac2c6002ac013418ab3b19a6aaaa1b96aa7ec95eaa1d5a1ca909ccaba8d2b317a854c495a81cbdcfa80442f3a7fb8958a7a3524ca7a34756a76f3fb1a743bb96a68b9523a6469128a610798ba588fb34a55cbd61a454e127a4050625a363877ba2febe36a257c8cf
  | 7, 8 => 0xcd12eb77cbdbb1fdcbbbebbacbb32b5bcb9f11bccb10e67eca351ed0ca0fed5cc926dd4dc90f67b6c87414b8c829e1b2c7ce7d67c70458cbc6745f39c65cab4dc647bb61c639282cc61e73d1c5e4e4c8c577fa23c55a2346c5321e52c4cb2b35c45af3f8c391feefc362495dc325296ac2dfe1a9c2cce697c2b9eebec2931cfdc27c6a58c1f98f10c163e87cc0d4ca20c07bc497c047c27ec02c5e6cbff17c52bf9f4a40bf96f89dbf863eebbf2e94b3bf2561c2be31eb63bdcc4f81bc2d3522bbe8538dbbc864ccbbb74196bbab58b5bbaadb1ebb8e082bbb22517abaa1e440ba9b00b4ba7e2584b9eb58bbb900b956b878ed4fb8191b40b7df36a2b710088c
  | 7, 9 => 0xe3bc4c74e3a95162e3931959e3803fc6e3520091e2ad2a9ae290784ce16fcc64e1693461e139f5b1e017cb01dfc005fcdf108b66deea97d0dedfcd84de8551abde2370f6de12c691dde270a5dd5234fadd1f7e3fdcd3cf97dc9f5b07dbef145fdbe17deddb78bcafdaf2f8e7dae355f5dad51e53da208f12d9ec8cf9d9c529f5d9c165f0d969bdaed8c02ba6d87e4588d775c87bd72e01d5d70629ebd633f60ad59032fad5669d3bd5253127d4e71ac7d4a27a0dd48eff2fd43ee6d4d4279398d40e5716d39f6052d225369ed1d9204fd142bd71d13922fdd130158dd0865a68d02833bacfd514a5cfa78bf2cf1ff9efce0c4f03cd886acdcd7fd6fccd3d5fe9
  | 7, 10 => 0xfa227f4ffa0f843dfa0eb0fff9973a36f98c8aadf982b92ff905cab7f8df323ff85763bff83d70a7f7335d8ef6e436e7f69ecdfdf6434feef63054dcf62f689ef5bd551cf5aa601df523895df494a606f44186f1f3bf6d37f33a0247f326be37f3196f4df308a004f2facd6ff2e465adf264f621f1eb37aef19545e5f14b4844f103ed86f0e783b6f00b8408efe3c371ef005496ee936416ee8ec002ee5d5774ee5c41c7edbd5e8cec2330c4ebcdba36eb8f734beb7c7839ea9f905bea7489f1ea658931ea137a1ee991ac6fe97b7a11e92d4776e918d9f8e85b1d81e80d3f34e7f9e7d9e7bf7392e6cb8b8be6955a90e635b6a6e5d3c32de4c8613ee48d0c5b
  | 7, 11 => 0xffd7375efefe296bfe3e28e3fe166a32fcd3aad1fc59ec52fc5978d2fbf45abefbd296bbfbac7233fb774876fb386520faa06856fa63eaae
  | 8, 0 => 0x179e92531795e8971735871e168f19c1165c071915dc6f6415c9f8f4155c76d3153db50e143b447a13e03d4013d5d67113753dcd13741cbf133a426f12afea60128e6dbe12859ef0120d0f3e1203cd3d11f56dd8118dea88113e8acd113370610fccaf800f0eb80d0f06994d0ebf39420e249e6c0dd52f760d85f2960c773f860c0d30c80bfe0a830b0609310a944c7d0a7c280e0a79ceff09b19a3509362f25090539cd089092cb087bdfb40833f08107fc0dbd07c4f17b074f616d06f173f9064e1a2f0630f1ee060b2a7f05a2ea150542e9eb04d9263803c2c1ef0335e21d02ca036002aad2c502364b0c0207384501dbcf08019a688e01203cb50028e6e6
  | 8, 1 => 0x36e56d9c3674907336703f89362d840b360b263134f24128343d60ba340a2dc33380ffa73375fbca32b0539f326090e2321af59831e4c1ee31caa44b3152d1b9311d5e6430f8a7682fc98a532f2a78582efa42272ed9eb762e8161812dc2dfc42d35ae4d2c54b4db2b61d0852a92cbe42a8b9da72a134ad9299e18fb2946da2728c93b4a281f543527b71d742763fe5f2603f20d23cd84de2337f35b232dfb762301d1c922b25479227957f7224177ba21eb7d352197367120e76f151f6c42e51f1de2f31d6cc1251cca14431bfa5e071b87837d1b676a4e1b097c1b1aea0a4d1adbd03c1a97e4a01a8a871e19d9378519cec22118391aa417f80b7217beeb92
  | 8, 2 => 0x5509264153a138d5536d36bc5288adbf5259d3f651e8ca485169f3c250a5f51e506e1bf94fb656414f0792e54e2db7b74e1ef0d14d8b8bdc4d654bd94d24897f4c976bcf4b8bd0864b68370a4a13c571493fdda94881287348729a87482b03834772ad2b475dbbe84732c7a146710d2045ec0c41454e05424518904744a1f912446de8f64464ac9d43007ac4426ce24241bedf3841a5e61041579f7d4127055140b95b38404bf199402ec0493ff68f7c3f9c28ee3f3c68383f2081f13ecda47d3ea9d6383e8e344a3e70b6583e5133443d4653de3cecc7523c4fa66a3bef7fd43ab9038339ee1c6f39dce9fb394fb8b438b598033794f8c7378e462f376d5ad8
  | 8, 3 => 0x73c806ee736d6e9f723112c271a4fca7712eded370c409cc709007b36ffb47d66ff842d26fdeeb236efb5b9c6ecbe70b6db13d6a6d7021b16c7230226bffd0086be59fe46b6945db69dfb63469a020e96992b6f76990f250698745fb6905f1de68cac957687be4eb677d361f670c27f96633c4bb661c891c6524127764fe0ced63e0daa3632cf89862c0d36d623d59bb621093cc619d587e5faa0f485f78e8c65ee1b02f5edd15ad5e46c38d5e1b5cf35d220a4f5c746d025c5f392f5c4adc025b74ce775a659f5159e4c199589d09ca58791bf557a2648957897d185783654a5709eed657071c3856cab36256bc14ea562f2b1055ce8c7e55ca6f1f55305970
  | 8, 4 => 0x93b4f31692e93b1e92b76c1d92271bc392251e76904481bd8fd5b8278fa7fb968ed83cbc8dbb17a38da96a018d7050208ca08ee28c3337a98bfe1f158bf9ac1f8bd5dd3d8acae67e8a80765f8a31c0758955c91a890870db887fc317880458ec878bfb77873abcfc86ac8cc885e7037d85ab354485618e778424601983f51b858216ab9881825f16815d8ac980f86743805cdfa17f4e6f717d7af2fe7c5139427bf5a68f7be7163e7be224367ba151157b9511f57a915ed17a73dcc579eed83c791f4af378bbf1df789c2ad6781bbe8876f5200b76ce8273769239d87680f2e67656ba3b76104223758352767546e97a74b531aa7432ac4a73f5bfea73d65445
  | 8, 5 => 0xbaf6b536b988c5cfb94a71c2b8d96746b8a6039ab87c35b6b873dd03b6c6f64cb54ee1f2b5416367b3a73663b2f317fab2ecfe63b270e6dfb23fc7a6b229dd29b1b9b89cb1835a13b12b8a76af8570ebaf547629aec60e88ae96951face824dbace7e354ac98ce43aba72f48ab2cfff0aaaa1b96aa83b7faaa179779a9950cc8a9167427a854886da7a34756a77df1eca7451c10a6c36e48a68b9523a68a021da6789a11a390573ea31aba40a2856c099ea809f79e7fde839e2ebeaa9d88b8ae9d74f3089d5b548d9c702a6a9c2db84899563c299953801d98c4220c9856c76d97e95e7b973ed5bb9710f95096dd9fc596a4d8cf95cf9faa95a5e40293ed392e
  | 8, 6 => 0xd8bf007fd8a178c2d89d82d7d87c10cfd85ec19bd6f86189d64c5e49d6416443d54d50f2d5485fe5d51ac2fbd4c82989d4950c5cd3803890d292fa8ed220727dd170931fd12c9509cf1ff9efcee4c0d7ce88a557cdfdc547cd75390ecd3d5fe9cd087d4bccb8ca87cc868f95cbf8a2e1cbc2a3a1cb56f0a8cb166e46cb0a7545caea6e3dcad798a1cacc134fca5a455fc93813c2c8056c20c7b2b977c74fc98cc749d4ecc66be3ffc665ab70c65b5b62c4fea445c2f82f95c28895cfc25b793ec24a4dcbc23db30dc1da9248c1c7c6d9c1a17268c15f4a0cc1162fb5bf932072bf77baedbf6f06c6bf203be4bd29a123bc61b383bc493651bbe65413bb055daa
  | 8, 7 => 0xf7e6f7f4f7071055f6b1a46cf65a6128f6177178f59ee1c6f59485d0f4ea3e47f4062968f3481209f2d2750bf2721ab8f2175564f1585dc2f11ca230f0ca0198f09436ceef56e089ef308c18ef1b75a1ee936416ed4cb68ced407379ed2e727aecc251f9ec49cb77eb937f53e9b0e5b2e8ec87bde81e9868e7919837e7484ecae6dbec66e6c9add1e6b6c017e682d354e6351d4ae5c574c0e548998ee3e7eb29e3db6be9e1777f9de086faa7e052c65fe04e20c1e04b7191e02ff8c6dffc3c88dff6d8e6dfdc66f4df995cf2df7e4a35df632782df4c7c1bdedce255dec9a6b6de2301cdddcd7784dd4e61d9dbed6b78db78bcafda67937eda3bba91d9690896
  | 8, 8 => 0xff12e046fefe296bfef3f0d1fea82cddfdae81a5fd6b0a0dfcfc83f7fbb7c077fbb07c3ffb4c7a98fb1df33cfae06f9dfad91c3efa8ae9a3fa6270ccf9cf5244f98822def8213c27
  | 9, 0 => 0xf4ea3e47dec9a6b6c2f82f95aa179779a31aba40904481bd6992b6f73f2081f131caa44b227957f719d9378513753dcd12859ef0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x4a190400c852080990841004214820200190202003204061064100250c8200841184010852080b002a900000c8101642904010832080290841014209420000118202c84208000064080b214820264290404c852080990a41016005520000190202c852080990841003210820000190203801548000064080b2108200
  | 6, 1 => 0x84190400c8520802104a1003214820200190203484208000064080b210820200190202c852080990a410025108200001902028c4208029084100000c810164290404c8520809302a9005210820284190401085208000064080800c81014a11840108320800000a080000c81018419040508320801288410060055200
  | 6, 2 => 0x84190400c84208019084101000c8101c40aa40188154801184a100000000024c0aa4010832080290641013210820284128400981548029064101250c82006429040508250802104a1006205520064128400003204059084100000c8101a4190400c84208080064080c21482024a19040000320405908410052108200
  | 6, 3 => 0xc8101c00aa4000000000a906410132148202c00aa40148320809908410032148202c40aa400c8250801908410062055200
  | 7, 0 => 0x40001081250c8200000000040000000c008408100012102000000040000000800000018000000100000004000000080000001800000020000000200038408004a08032148202002902040042040800000018000a102000000040005040000030810000e1000019020200028400000308132148202
  | 7, 1 => 0x1420000028400000000080000003000000060000000400000010000000100000006000084000000001000c81010012820000000004000908000014100000000000000000c000108100000003000000000000000400640810000000000210200000000080000000001481000000000200048400000508100000002
  | 7, 2 => 0x210200000000080064080001481020000000000000004000908100000002001902040000000c000708100000001002902040000000000a4080000c81000002820000000008000a080000161020000c204000084000005081000000010029020400320408000b081000c81010000000400154400008408000016100
  | 7, 3 => 0x19020200038408000000080000002002802000015440000840800000610000000006004204000000001800061020000000600038400000000080000002000000060000840000000018000000100000000c85208080000000801081020001c204000584000000000000061000000000400058408000308100012100
  | 7, 4 => 0x210200000284000000001800000010000000200048400000908000014100001902020000000c000108132108200001902000015440000a408000000003002102040005040000000000000000100000006003204080001080000000030000000600000004000708000002100000000000000000c00a008000000002
  | 7, 5 => 0x20000840800000010000000000190204001544000000000000941000000000000000004000308000014100000000040000000c000000180108100001902040052040800000010009410000000002000000000001081000000000000000400000000000b081000000020000420400000000000000100000000
  | 7, 6 => 0x24200000000000000001800000010001c204000184080000000000000036429040400000004000000100002100000000060000840000000000000a102000142040001840800000010000000000280200003204080000000800061000000000200320404000000000000001000000020000000c00a40810000e100
  | 7, 7 => 0x60000000c0003080000000030019020400000008000308000000003000aa200000000040001080000000020002420400500400000a080000c810100028200000000000084080000061020001c2040000000400000018000000000000000000000000064080000000020000c20400320400000708100014100
  | 7, 8 => 0x190204003204000000001800000020000000400000001908410000002102002902040025040000a40810000000000118202003204000000001800000010001c200000504000003081000000020001c20000008400000000080002102642104000000000c0000000800000020000000000420400000908000000003
  | 7, 9 => 0x2000184080007080001481020019020000008408000508100014100002102000000000c0064081001081000012820000000008000b081000161020001420000018400006408100000000000aa200000000080001080000000020000000200000004000000080000002002102000005840800a4081000c8100
  | 7, 10 => 0x142000005040000070810000610000000002000000000000001000c8101000000040000000000050810001610200000006c852080800000010000210000000006000000000000001800000020001c200000000000007081000000030000000600320404002a88000000002000aa200000000080000001800c8102
  | 7, 11 => 0x190200005204000001081000c81000000000000000004000000180000001000000060000000c000508000014100000aa2000015440000a408100000003000000020000000c0000001000021000019020000038400000908100000000000000060000000590841000000000300190202002304000000001800c8102
  | 7, 12 => 0x420400520408000000000006100000042009815480000640810000000100000006000000080000001000000020001c200003204080000000000000000000000000154400000b080000000000000000600000004002a8800000610000000002000504000001081000000000021020000320408008408100108100
  | 7, 13 => 0x1c2040000000400000018000a102002102000000000c0003081000000016421040000000004000000180055100000000040032040800050800000610200190200000000080000000800941000001c2000000000400a4081000000020000000600000004000b080000161020000000400000000000000000000002
  | 7, 14 => 0x4200000000000007080000000010002420000038400008408100000003000142040000000800000000000610200210200000000040003080000000020000000600000008000000080000000000142040000000c00a408000012100000000020005040000840800000a1000001c20400000004000000000000003
  | 7, 15 => 0x6000000080000001b210820000000000000000000009081000c81000000000600038408000a080000000010000000600250400004a08000108100000000020000000c004a080000000020000000200000008008408100000000000242040023040000010810000a1020000000000000000000000100016100
  | 7, 16 => 0x24200000584029084101000000030000c20000018400006408000000003000000020000000400000018000000000000000000000040000000800000000000000200000004002a8800000a10000000006000000000000000000c810100000006000284000000001000c81010011820000000008000000180000002
  | 7, 17 => 0x600058408000000180094100000142000000000c000000160055200000000060004840800000018000610200000004000384080000001000c8101000000020000840000000008000000100210200000000040000000800000000001c200001544000000000000061020029020400520408000000100000001
  | 7, 18 => 0x28020000028400000308000000000642104000000000800000008000a10200024204000000080000001800c81000002c204c85208080000001000c81000000420108320800000000000000000000aa2000000000c0000001000000030001420000028408000b08100000002001902000000000800a408100000002
  | 7, 19 => 0x42040000840990841000010810200000002000000080000001800000020000000694420800000908000000001000000060004840000000008010810200000006000000040000001000000010029020400000008000708000012102001902000000000990a4101001481000000000400058400000b0800000a102
  | 7, 20 => 0x2902000000000400090800000a10000000000000000000000000000000010000420400000008006408080000000001902040032040800840800000e10000000000c842080800a408100000003000000060000000800000018000a1000000000200520408004a080000061000000000600058400000000080000001
  | 7, 21 => 0x1c20400038408004608000000001000000060000000800050810000a102000000020000000c00000010000000200014204000184080003081000c8102002102000000000c00a4081000121000002c2040000000800840810000210000000006000000040000001d20c82020002c20000000000000000180000001
  | 7, 22 => 0x100016100000000040000000c00000008001210200024200000584000084080000000020001420000000004000b08100000003
  | 8, 0 => 0x6000584080000000000000000000000000000000000000080000001000000020000000c00000010000000300190200000000080000001800000030000000000000008000000000094100000000020000000c000000180000002000000040000000c000000000000001000000000000000c000000080002100
  | 8, 1 => 0x40000000c00000000000e100000000000000000400000010000000200000004000000040000001000000000000000400058400000000000006100000aa2000000000000000000000a10200000006000000080084080000000030000000600000000000a080000000020000000000000008008408100016100
  | 8, 2 => 0x20000000400320400000000180000000000000040000000800000000000000200000004000000040000000800000010000000200000008000108100002100000000040000000c0000001000000010021020400154400000000100000002000000000000000c000000100012102
  | 8, 3 => 0x400000008000b0810014810200000004000000040000001800000020002c2000025040000840800000e1000000420000000000000000100000003000000000000000000a40810000000300000004004204000003080000000020000000600058400000000100000000000aa20000000000000000000000000
  | 8, 4 => 0x2000000080000001000000000000000000000004000000000000000000000000001840000000010000000100000000000000000000001001081000000000400000008000908100000002000000060000000c00000018000000200000004003204000000001000121000001420400250400000000000000003
  | 8, 5 => 0x40000000000000000000a1000000000200000000000000100002102000000040000840000000000000000200290204000000000000000000000020000000000028400000000180000001000000060003840000000008000000000000000000000040000001000000030000000000420408000000000006100
  | 8, 6 => 0x1840800000008000610000000004000000040001080000000000000000000320408000b080000000030002c2040000000800000000000000100290204000000080000000000000000019020400000000006408000000002000042040000000c0000000000000020000000000000004000000180094100
  | 8, 7 => 0x142000000000800030800000000200000000000000000000000000000010002420000000004000108100000001000000040003840800000000010810200000000000284000000001800000000000000400018408000508100000001000000000000000800640800000e1020002c20400038400004a08000000000
  | 8, 8 => 0x40001840800000010000000000000002000000040000001800021020000000200000000000b0800000000000000002000000080000000000000000000000400000004000000100000002000242000032040800000018000000000000004000384000000001000000020000000600000008000000180000002
  | 8, 9 => 0x40000000c0007081000000020001c204000000080009080000141000000c2040000000c00000000000000100000002000000040000000000000000002c2000000000800000000000000200000004000000000000001000c810200000006000284000000000001481020000000400038408006408100000003
  | 8, 10 => 0x80000000000000000000000200008408000000100000000000000040000000c0000000000000000000000600000008000000080000003000000040002840000000000000000300000004000000080000000000000020000000200000008000000100000000000282000000000c000000180000003
  | 8, 11 => 0x1420000000000000308100000003000000000000000c000000080000001000000000000000000000008000000300000006000000040000001000551000000000400000004000000100014100000000000000000000640810000000200000000005204080009080000551000000000400000008000000000000000
  | 8, 12 => 0x142000000000c000000100000000000000040004840800000018000000100000000004204000000000800141000000c20400000000000000180000000000142040000000c0000001000121000002420400000000000000100000002001902000042040000000010000e1020001c20000000008000508100000003
  | 8, 13 => 0xa40810000000000000004000000080000001000000000000000400320408000000180000001000000040000000c0000001000000010000000000000000000000100000001000000020000000400010810000000200000006000000000000000000000030000000000000000000000180055100
  | 8, 14 => 0xaa20000000004000b0810000000300000000002504000000001000000020001c2040005040000000010001610200000006000084000000001000061020002420400000008000000100000000000242000042040000000008000000000000002000000000000001000000020000000400000004000508100000000
  | 8, 15 => 0x2000000080007080000000000000000000000000008408100000000000000060000000c000308000002100000000000000000400000018000000200000000000484000084081000c8100000000000004840800000018000000200128200000000040000001800000000000000400320400000508100002100
  | 8, 16 => 0xa080000000020000000400058408000708000000002000aa20000000000000000180000002002102000000000c0000001800000030000000400018400000000180000000
  | 9, 0 => 0x4000000080000001000000020000000000000008000000100000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 1 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 2 => checkCutEntry dom_63 roots_63 8 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 7 s ws hint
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
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 57 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 57 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_544 : ∀ i, 544 ≤ i → i < 557 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 544 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 557 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256))))) (range_split (range_split (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400)))) (range_split (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464)) (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))))))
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
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1906 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 1904 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1906 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336))) (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)) (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464))))) (range_split (range_split (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576))) (range_split (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)) (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)))) (range_split (range_split (range_split z7_720 (range_split z7_736 z7_752)) (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816))) (range_split (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880)) (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944)))))) (range_split (range_split (range_split (range_split (range_split z7_960 (range_split z7_976 z7_992)) (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 z7_1056))) (range_split (range_split (range_split z7_1072 z7_1088) (range_split z7_1104 z7_1120)) (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 z7_1184)))) (range_split (range_split (range_split z7_1200 (range_split z7_1216 z7_1232)) (range_split (range_split z7_1248 z7_1264) (range_split z7_1280 z7_1296))) (range_split (range_split (range_split z7_1312 z7_1328) (range_split z7_1344 z7_1360)) (range_split (range_split z7_1376 z7_1392) (range_split z7_1408 z7_1424))))) (range_split (range_split (range_split (range_split z7_1440 (range_split z7_1456 z7_1472)) (range_split (range_split z7_1488 z7_1504) (range_split z7_1520 z7_1536))) (range_split (range_split (range_split z7_1552 z7_1568) (range_split z7_1584 z7_1600)) (range_split (range_split z7_1616 z7_1632) (range_split z7_1648 z7_1664)))) (range_split (range_split (range_split z7_1680 (range_split z7_1696 z7_1712)) (range_split (range_split z7_1728 z7_1744) (range_split z7_1760 z7_1776))) (range_split (range_split (range_split z7_1792 z7_1808) (range_split z7_1824 z7_1840)) (range_split (range_split z7_1856 z7_1872) (range_split z7_1888 z7_1904)))))))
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
private theorem z8_944 : ∀ i, 944 ≤ i → i < 945 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 944 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 945 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336))) (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)) (range_split (range_split z8_416 z8_432) (range_split z8_448 z8_464))))) (range_split (range_split (range_split (range_split z8_480 (range_split z8_496 z8_512)) (range_split (range_split z8_528 z8_544) (range_split z8_560 z8_576))) (range_split (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640)) (range_split (range_split z8_656 z8_672) (range_split z8_688 z8_704)))) (range_split (range_split (range_split z8_720 (range_split z8_736 z8_752)) (range_split (range_split z8_768 z8_784) (range_split z8_800 z8_816))) (range_split (range_split (range_split z8_832 z8_848) (range_split z8_864 z8_880)) (range_split (range_split z8_896 z8_912) (range_split z8_928 z8_944))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 51 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 51 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (9756799187768634126284987276746782583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [6, 0]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [14, 2]⟩, ⟨.or, [8, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_95971__k11_aux

theorem PEqualNP.Outside.V_meta_95971__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9756799187768634126284987276746782583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9756799187768634126284987276746782583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95971__k11_aux.upper, PEqualNP.Outside.V_meta_95971__k11_aux.lower⟩
