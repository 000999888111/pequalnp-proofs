import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96424__k11_aux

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

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x757777707577777075777770757777707577777075777770757777707577777
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xf5f5f5f0f5fffff0f5f5f5f0f5fffff0f5f5f5f0f5fffff0f5f5f5f0f5fffff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x357575707577777035757570757777703575757075777770357575707577777
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x757377707573777075777770757777707573777075737770757777707577777
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x1357135737773777575757577777777713571357377737775757575777777777
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0x3ff33ff0fff3fff03ffffff0fffffff03ff33ff0fff3fff03ffffff0fffffff
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x357135707573777035757570757777703571357075737770357575707577777
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (21, 5), (7, 6), (11, 9), (11, 10), (28, 12), (15, 13), (29, 13), (15, 14), (30, 14), (19, 17), (21, 17), (19, 18), (21, 20), (28, 20), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (27, 26), (30, 26)]
def r1sG : List Nat := [3, 3, 7, 21, 7, 11, 11, 28, 15, 29, 15, 30, 19, 21, 19, 21, 28, 23, 30, 28, 27, 29, 27, 30]
def r2sG : List Nat := [1, 2, 5, 5, 6, 9, 10, 12, 13, 13, 14, 14, 17, 17, 18, 20, 20, 22, 22, 24, 25, 25, 26, 26]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [16557350650113]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x36dd1a13
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000f0f0f0f0ff00ff00f0f00000ccccccccaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x57085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffa88afaf9cfd0fe0afaa88d65d7772f77f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff000078f9cf80fe0078000c64c5230332d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 6 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 6 := S_31.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(21, 5), (37, 5), (28, 12), (29, 13), (45, 13), (21, 17), (21, 20), (28, 20), (28, 24), (29, 25), (37, 33), (37, 36), (45, 41), (45, 44), (60, 44), (53, 49), (53, 52), (60, 52), (60, 56), (61, 57)]
def r1sG : List Nat := [21, 37, 28, 29, 45, 21, 21, 28, 28, 29, 37, 37, 45, 45, 60, 53, 53, 60, 60, 61]
def r2sG : List Nat := [5, 5, 12, 13, 13, 17, 20, 20, 24, 25, 33, 36, 41, 44, 44, 49, 52, 52, 56, 57]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [67333226038533]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333333300000000cccc0000cccc0003300330033003300c0c0c0c0c0c0c0c2222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc12fc3ede739cfffff9be7b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00f83e0c731c368df8963b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 6 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 6 := S_61.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (21, 5), (37, 5), (7, 6), (11, 9), (11, 10), (28, 12), (15, 13), (29, 13), (45, 13), (15, 14), (30, 14), (19, 17), (21, 17), (19, 18), (21, 20), (28, 20), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (27, 26), (30, 26), (58, 26), (35, 33), (37, 33), (35, 34), (37, 36), (39, 38), (43, 41), (45, 41), (43, 42), (58, 42), (45, 44), (60, 44), (47, 46), (62, 46), (51, 49), (53, 49), (51, 50), (58, 50), (53, 52), (60, 52), (55, 54), (62, 54), (58, 56), (60, 56), (59, 57), (61, 57)]
def r1sG : List Nat := [3, 3, 7, 21, 37, 7, 11, 11, 28, 15, 29, 45, 15, 30, 19, 21, 19, 21, 28, 23, 30, 28, 27, 29, 27, 30, 58, 35, 37, 35, 37, 39, 43, 45, 43, 58, 45, 60, 47, 62, 51, 53, 51, 58, 53, 60, 55, 62, 58, 60, 59, 61]
def r2sG : List Nat := [1, 2, 5, 5, 5, 6, 9, 10, 12, 13, 13, 13, 14, 14, 17, 17, 18, 20, 20, 22, 22, 24, 25, 25, 26, 26, 26, 33, 33, 34, 36, 38, 41, 41, 42, 42, 44, 44, 46, 46, 49, 49, 50, 50, 52, 52, 54, 54, 56, 56, 57, 57]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [51879698563329]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 18
  | 6 => 75
  | 7 => 34
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcf7b56bf
  | 5, 0 => 0xfb840f01f4168701ea97df12b18dbd12a63d882fa5ee940e9a58a624808067766eb78dfd6e8795176489c366638fb5e131d283302e57ee222393bfa61a59990d15d62fa0094262c7
  | 6, 0 => 0xd6443990d43a869fd11892cecf352890ce1b7673cb80fd1bcad7f953ca3cd449c70cbdc8c70c5a48c2d474bfbebd2cbbbbc01f92b0b62913b03b1c5faa1ba8b3a8fc3611a30cf008a1c9ba379d44baad983d13b88c0b847c84fccbd184e5599f8061f0327c19cf5e7a98c065764d3db573ce23596ef5db1660c081b75cfc81f05c6222725931249a58bcfd2355239fa450c9f45048bfad1f48ab481b43cfd02243a4ce57419260b73e51fe3b3d7b1e3a3cc117773bcc4b8e34bd92e33387c5c43123d1e430b17a1b2e00a7792ad82ba321f40ce01e4065cd1c879ee11ae554351780280515d62fa012865704107a54a00feca8e60ae213d904e466b6031fab5e
  | 6, 1 => 0xfdf4a2a0f61649e1f57b24d7f3181916eb0c2808e7ea3437e4e004dee2a22ed1e2295a12e0e498f6d7fb8f7b
  | 7, 0 => 0xf92dd199f61649e1ee12c54deab44034e5f2c308d43a869fc68acfd0c43bc065c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa42346309437159c8ff96af68f8b65ae8302b3d68061f03277cbd18269904ec95d017f515c6222723ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf17a485a0167ebc1d
  | 8, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffaa0000ffaa0000f0a0f0a0f0a0f0a0aaaaaaaaaaaaaaaaffffffffaaaa0000ffaaaaaaffaaaaaaf0f0f0f0f0f0f0f0cccccccccccccccc
  | 0, 1 => 0xffff0000ffff0000ffaaffaa00000000ff000000ff000000fcfcccccfcfcccccfffff0f000000000ff00ff00ff00ff00f0f00000f0f00000cc88cc88cc88cc88
  | 0, 2 => 0xffa00000ffa000005555555555555555aaaa0000aaaa000000000000ffffffff0f0f0f0f0f0f0f0f0055ffff0055fffffffffffff0f000003333333333333333
  | 0, 3 => 0xffff0000fffffffff0f0fffff0f0ff00ffffff00fffff0f0a0a0f0f0a0a0a8a8a8a8a8a8a8a8ffaaffaaffaaffaa0055005500550055f0f0f0f0f0f00000
  | 0, 4 => 0xff00ff00f000f000ffffaaaaffffaaaa00ff00ff00ff00fffc00fc00fc00fc00ffffff00ffffff00ffaaff00ffaaff00fff00000fff00000aaffaaffaaffaaff
  | 0, 5 => 0xfff0fff0fff0fff0f000f000f000f00000ff000000ff0000fafafafafafafafaa0a0a0a0a0a0a0a0ff00f000ff00f000ffffffffffff0000ff00aa00ff00aa00
  | 0, 6 => 0xff00cc00ff00cc00ff00ff00ff00000000ffffff00fffffffcfc0000fcfc0000ffffccccffffcccc5500550055005500aa00aa00aa00aa00ffa0ffa0ffa0ffa0
  | 0, 7 => 0xfcfcfcfcfcfcfcfcffccffccffccffccfffffffff0f0f0f0eeeeeeeeeeeeeeeeffffffffff00ff00ffffffffccccccccffffffffaaaaaaaaffff0000f0f00000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0x1c6040594708101551cf148114e1810045181004514718011350cd0401147040112544d040114718111053ce140114734c04452ca240114718120451c604011471850045
  | 5, 0, 1 => 0x1cd60011475c10045
  | 6, 0, 0 => 0x1cf34101661e334100461cf88100461e128100461cf28441361cf04080461cd04900461ca0044df61de289004600718100451cf74100463da38100461cf29c00461cf28101b63da04011461cf0401196
  | 6, 0, 1 => 0x1cf34100461dd04011f63ca0044d461cf68101661cd04011561cfa810046a4734100461cf04442561cfa0100461cf9c100461cf28101661e628101561c100495f63ca04441462810047d461cf9010046
  | 6, 0, 2 => 0x1cf28059361cd04011f61cf28c04461cf04012d61cf08100461cf28159061ca04059f61cf68120461cf68100461cf18100463c100495461cf2ac02b61cf68500461cf29800461cf0044e561cf2850046
  | 6, 0, 3 => 0x1cf04013561cf28011361c628100461cad0100461cf68111061f334100461cf0405a561cf0405b261da04011f61cf34011363ca04059461cf68103161cfc0100461cfbee00461ca04011f61cf3411106
  | 6, 0, 4 => 0x1ca04441f61cf04012561cf04013261f828100461cf68011361da18100461cfdc100461cfd8100460cf28100463cd040114644f2810046
  | 7, 0, 0 => 0x1cf2ac04011c73ca04013170073da04011873ef28100470073ca04011ba1cf28100470073cd0401187ccf28100470073ca04059873ca04011371cf68a04011f91cf28100471e63ca04011c73ca04011671cf28d04011c73ca04011f7
  | 7, 0, 1 => 0xf28100451873fe2810047f473ca04011c01cf28011361cf281b8011c73ca04011571de3ca04011e91cf28100471cf281f0011c01cf2811106ec73ca04011c73ca04012570072810047d878cf28100471cf281004adc73ca0490047
  | 7, 0, 2 => 0x1cf2bf04011c01cf0401256
  | 8, 0, 0 => 0x1cf2810046
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffc000810fffa807ffe508af2f2d2bebf3cc5757f9cbdeffffffffdcbcc18fffffffffffffaf2f2d2bebf3c5cdcdaf5972e7
  | 0, 1 => 0xfffa807ffe508ffffffc000810fa8a807f42500fffedaffff7efffffad4000810fa8ff07f43fc0af2a002bea5085cdcdaf5972e7
  | 0, 2 => 0xffaa807fea5083a8a806342100c570001cbc4080000003fff7ef50d0d2d4140c300057f8001af7ffffffebead18a323250a68d18
  | 0, 3 => 0x57f8001af7ffffad7ffff3cfa8fffff43ff7af2f2d2bebf3cc5757f9cbdefffffffffffffff0000000000000af2f2d2bead18
  | 0, 4 => 0xfa8ff06b43f00fffffffffffff05700f80bc03ffa8ff07f43fc0fffff07ffffc8fffff07ffffc8ffaa807fea508c5757f9cbdeff
  | 0, 5 => 0xffaffd7febffcaa0f202b43f0005700000bc008ef7f7fbffffff85252d08a9e3cfa8fa07f43f00fffffffffed18fa8ff07f43fc0
  | 0, 6 => 0xfa8ed07f437c0fa8ff07f42d0005757f80bdafffffa807ffe508fffedaffff7ef3a8a806342100c005701c01ec0ffaffd7febffc
  | 0, 7 => 0xffffffffffffffedffaffd7fe7ffffffebebf3cddfdfffdbfeffffffffff43fd0fffffff597af7ffffffdcbdefffffa806bea508
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffff8000000f030007e0c000000f000003f1cc030318c0ce5dffffff8c0c000f03031fe0ce5d0f0f0c01e3f3c0cccca71930a2
  | 0, 1 => 0xfff0007ffc000f03ff18000000f000007e000000fccca71f30a2ffff0c0000000f00ff07e03fc00f000001e0000000cc07003080
  | 0, 2 => 0xf000007e000003fcfce73f31a2c030000c0c0000000007fffffff0f0f3fe1c0c30fcfff81f3fffffffff81e0000f333358e6cf5d
  | 0, 3 => 0xfff8003fffffff0c7ffff3cf00ffffe03fff0f000001e0e1c0000000000e1cf03ff1fe0ffdd0fc00e01f00220f0f0c01e0000
  | 0, 4 => 0xf00ff00003f00fff031fffce5d0ff00f81fc03f000fc07003f80fffff07ffffc0f03ff07e0ffc0ff00007fe0000cff03f8dfce7f
  | 0, 5 => 0xff0ffc7fe3ffc000f000003f000ff00001fc000cf3f3d8deff7d0000000000e1cf00f007e03f00fffffffffc000f000307e00e40
  | 0, 6 => 0xf00cc07e03080f00ff07e000000fffff81fffff0fc00071f0000fffcca7fff0a2300fc07203180c000300c00e40f00ff07e03fdc
  | 0, 7 => 0xfcfce71f3fbefccffa7f93fe2ffffff81e3f3cccfcfbfd9fefffffffffe03fc0fffffff1930a2ffffff8c0ce5dfff00001e0000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 64 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 64 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 64 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 64 then wireAt i else 0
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
  | 5 => 2
  | 6 => 21
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc68a8c935fb2627c
  | 6, 0 => 0xfd76da79f9a8b337ee12c54decdb2a90e6527f1cdb2c04c2cc3c097fc060a091bd15572db9653685b749d50aacd99b9697942172902d5b0c8a7a9a9d6e13b83669904ec951b439c43c394efb1658ec560eccb740
  | 7, 0 => 0xfe971ab2f9554771c708d5a6c0a94172a0e1879562a89ff74e31041e46d9577144efaef6448b584219570811
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x12020108100
  | 6, 0 => 0x200000000008000000000200001000000000040000000000000008000000000200001000008000000000000001
  | 7, 0 => 0x200000000008000040000200000000000000040000200000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 1 => checkCutEntry dom_61 roots_61 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 21 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 75 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 75 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 9 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 9 := S_63.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (21, 5), (7, 6), (11, 9), (11, 10), (28, 12), (15, 13), (29, 13), (15, 14), (30, 14), (78, 14), (19, 17), (21, 17), (19, 18), (21, 20), (28, 20), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (27, 26), (30, 26), (67, 65), (67, 66), (71, 69), (85, 69), (71, 70), (78, 70), (75, 73), (75, 74), (78, 74), (78, 76), (92, 76), (79, 77), (93, 77), (83, 81), (85, 81), (83, 82), (85, 84), (92, 84), (87, 86), (94, 86), (92, 88), (91, 89), (93, 89), (91, 90), (94, 90)]
def r1sG : List Nat := [3, 3, 7, 21, 7, 11, 11, 28, 15, 29, 15, 30, 78, 19, 21, 19, 21, 28, 23, 30, 28, 27, 29, 27, 30, 67, 67, 71, 85, 71, 78, 75, 75, 78, 78, 92, 79, 93, 83, 85, 83, 85, 92, 87, 94, 92, 91, 93, 91, 94]
def r2sG : List Nat := [1, 2, 5, 5, 6, 9, 10, 12, 13, 13, 14, 14, 14, 17, 17, 18, 20, 20, 22, 22, 24, 25, 25, 26, 26, 65, 66, 69, 69, 70, 70, 73, 74, 74, 76, 76, 77, 77, 81, 81, 82, 84, 84, 86, 86, 88, 89, 89, 90, 90]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [87202046476545]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 5
  | 6 => 10
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x9f5bf8257349524a6f8349e56b73c00a15e62e00
  | 6, 0 => 0xfe90c564b6d73b30981c673a755dd770674e85b7635fad675ced9cb050f5b8614a3b0f092045feb6
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0cccccccc0000000088888888ffff000000000000ffff0000f0a0f0a000000000f0a0f0a0cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | 0, 1 => 0xffffffff00000000aaaaaaaaffaaffaa00000000ffaaffaaffffffff00000000ffff00000f0f0f0f000000000f0f0f0ff0f0f0f000000000f0f00000ff00ff0000000000ff000000f0f0000000000000f0f00000f000f00000000000f000f000
  | 0, 2 => 0x3333333300000000333333330000ffff000000000000ffff55555555000000005555555500ff00ff0000000000ff00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x43ac415228c20aa502081487304aa4188205
  | 6, 0, 0 => 0x21cc19818e610640621cc288188610600621902081887309e16238c20818e6488206690e6105887105806
  | 7, 0, 0 => 0x87308206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfd0ff07e87f82bebe795f5f9cd655fba92d5dfffe811ffea88afaf9e57d7e735957efacbd7772fc6fb979dfffffffe001000
  | 0, 1 => 0xffffffb97ddfffffffffffffffffffffffea21414186a0a063afaf9e57d6a23f43fc1fa1a80afaa0457d2a22b43e415a1f80
  | 0, 2 => 0x29aa0414d0a200017ee0015778d039046862000bc03e05e01f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80fe07c07f801e3c780f1f9cc640d90000003ffc001ffe000000f060007e331903658c9c52303c269818cb7fffffe000000
  | 0, 1 => 0xffffff9818cb7e0ff9bf07fedfffffffff8003e1c387f0e063078f1e03c0003e03f81f0000007800003c0000003c00001f80
  | 0, 2 => 0x39bf269cd8eb4003ffe001fffcfc3d967e73481fc07e0fe01f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 20 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 20 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 20 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 20 then wireAt i else 0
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
  | 5 => 1
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xafc29a99
  | 6, 0 => 0xdc0183aab0c8aba1a78dd66ba156812683d52acc
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x108100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 21 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_111
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (37, 5), (7, 6), (11, 9), (11, 10), (15, 13), (45, 13), (15, 14), (78, 14), (35, 33), (37, 33), (35, 34), (37, 36), (39, 38), (43, 41), (45, 41), (43, 42), (106, 42), (45, 44), (47, 46), (110, 46), (67, 65), (67, 66), (71, 69), (101, 69), (71, 70), (78, 70), (75, 73), (75, 74), (78, 74), (106, 74), (78, 76), (79, 77), (109, 77), (99, 97), (101, 97), (99, 98), (106, 98), (101, 100), (103, 102), (110, 102), (106, 104), (107, 105), (109, 105), (109, 108), (110, 108)]
def r1sG : List Nat := [3, 3, 7, 37, 7, 11, 11, 15, 45, 15, 78, 35, 37, 35, 37, 39, 43, 45, 43, 106, 45, 47, 110, 67, 67, 71, 101, 71, 78, 75, 75, 78, 106, 78, 79, 109, 99, 101, 99, 106, 101, 103, 110, 106, 107, 109, 109, 110]
def r2sG : List Nat := [1, 2, 5, 5, 6, 9, 10, 13, 13, 14, 14, 33, 33, 34, 36, 38, 41, 41, 42, 42, 44, 46, 46, 65, 66, 69, 69, 70, 70, 73, 74, 74, 74, 76, 77, 77, 97, 97, 98, 98, 100, 102, 102, 104, 105, 105, 108, 108]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [51879698563329]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1325e2ab
  | 5, 0 => 0xf7f03da5d79446c3c141b0a4ac54115b9120d4c252d18eaa27ea2938268c3fea053dac5f
  | 6, 0 => 0xf7f03da5cd448f3fb1606fc2b00286748166842f4f834f503df0cace2c92a7901a971b4c
  | 7, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555000055550000555500005555ff000000ff000000000000000000cccc0000cccc0000cccc0000ccccffaa0000ffaa0000000000000000ffff000000000000ffff00000000f0f00000f0f00000f0f00000f0f0aaaa0000aaaa0000aaaa0000aaaacc880000cc880000888800008888
  | 0, 1 => 0xff000000ff000000ff000000ff0000ff000000ff0000ffff0000ffffffaa0000ffaa0000aaaa0000aaaacc000000cc0000000000000000000f0f00000f0f00000f0f00000f0fcc880000cc880000cc880000cc88ffff0000ffff00000000000000003333000033330000333300003333
  | 0, 2 => 0xffff0000ffff0000aaaa0000aaaacccc0000cccc000000000000000000ff000000ff000000ff000000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x311426570c450a8c456854622858a3285665189414a8c4141946229cca3114245
  | 6, 0, 0 => 0x31142651bc4590586f1050961bc453a586f1142961bc4509986f114316188a182586f285696
  | 7, 0, 0 => 0x6f114296
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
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
  | 0, 0 => 0x8c8390480400fc8ff04804009ed7fbedaef7ffffffc80400fff9047ff908e72e9e72d79c737c6fb7fbff9ed7fbedaef7
  | 0, 1 => 0xfc8ff07f07e003700fb7fbffffffffffffff9c87f048040018d1618d28639ed7fbedaef7ffffffc80400612804125108
  | 0, 2 => 0xffffffffffff9ed7fbc8040003700f80f81f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcfc3d97ce652f80fe000000006c1d96ca652f83fe6800000fff0007ff800c70e1e70c79c303c268319ad0001c0000000
  | 0, 1 => 0xf80fe07f07e007f01ffffffff83fe68319ad0001c000000038f1e18f38630001c06c0640ffffff800000f93e269359ad
  | 0, 2 => 0xffffff8319ad06c1d900000007f01f80f81f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 19 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 19 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 19 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 19 then wireAt i else 0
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

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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

namespace S_126
def pairsG : List (Nat × Nat) := [(28, 12), (30, 14), (78, 14), (28, 20), (30, 22), (28, 24), (30, 26), (58, 26), (58, 42), (106, 42), (60, 44), (62, 46), (110, 46), (58, 50), (60, 52), (62, 54), (58, 56), (60, 56), (78, 70), (78, 74), (106, 74), (78, 76), (92, 76), (92, 84), (94, 86), (92, 88), (94, 90), (122, 90), (106, 98), (110, 102), (106, 104), (110, 108), (124, 108), (122, 114), (124, 116), (126, 118), (122, 120), (124, 120)]
def r1sG : List Nat := [28, 30, 78, 28, 30, 28, 30, 58, 58, 106, 60, 62, 110, 58, 60, 62, 58, 60, 78, 78, 106, 78, 92, 92, 94, 92, 94, 122, 106, 110, 106, 110, 124, 122, 124, 126, 122, 124]
def r2sG : List Nat := [12, 14, 14, 20, 22, 24, 26, 26, 42, 42, 44, 46, 46, 50, 52, 54, 56, 56, 70, 74, 74, 76, 76, 84, 86, 88, 90, 90, 98, 102, 104, 108, 108, 114, 116, 118, 120, 120]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [139081745697804]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffe04ffe03f0fc3edfbfffffffffeda7eedc7f6bf4f6ef5bffffc1204
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00ffc03e0f83e0f8c739ec7f9cda1e4dc1f28f472ef5bffffc0000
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (21, 5), (37, 5), (7, 6), (11, 9), (11, 10), (28, 12), (15, 13), (29, 13), (45, 13), (15, 14), (30, 14), (78, 14), (19, 17), (21, 17), (19, 18), (21, 20), (28, 20), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (27, 26), (30, 26), (58, 26), (35, 33), (37, 33), (35, 34), (37, 36), (39, 38), (43, 41), (45, 41), (43, 42), (58, 42), (106, 42), (45, 44), (60, 44), (47, 46), (62, 46), (110, 46), (51, 49), (53, 49), (51, 50), (58, 50), (53, 52), (60, 52), (55, 54), (62, 54), (58, 56), (60, 56), (59, 57), (61, 57), (67, 65), (67, 66), (71, 69), (85, 69), (101, 69), (71, 70), (78, 70), (75, 73), (75, 74), (78, 74), (106, 74), (78, 76), (92, 76), (79, 77), (93, 77), (109, 77), (83, 81), (85, 81), (83, 82), (85, 84), (92, 84), (87, 86), (94, 86), (92, 88), (91, 89), (93, 89), (91, 90), (94, 90), (122, 90), (99, 97), (101, 97), (99, 98), (106, 98), (101, 100), (103, 102), (110, 102), (106, 104), (107, 105), (109, 105), (109, 108), (110, 108), (124, 108), (115, 113), (117, 113), (115, 114), (122, 114), (117, 116), (124, 116), (119, 118), (126, 118), (122, 120), (124, 120), (123, 121), (125, 121)]
def r1sG : List Nat := [3, 3, 7, 21, 37, 7, 11, 11, 28, 15, 29, 45, 15, 30, 78, 19, 21, 19, 21, 28, 23, 30, 28, 27, 29, 27, 30, 58, 35, 37, 35, 37, 39, 43, 45, 43, 58, 106, 45, 60, 47, 62, 110, 51, 53, 51, 58, 53, 60, 55, 62, 58, 60, 59, 61, 67, 67, 71, 85, 101, 71, 78, 75, 75, 78, 106, 78, 92, 79, 93, 109, 83, 85, 83, 85, 92, 87, 94, 92, 91, 93, 91, 94, 122, 99, 101, 99, 106, 101, 103, 110, 106, 107, 109, 109, 110, 124, 115, 117, 115, 122, 117, 124, 119, 126, 122, 124, 123, 125]
def r2sG : List Nat := [1, 2, 5, 5, 5, 6, 9, 10, 12, 13, 13, 13, 14, 14, 14, 17, 17, 18, 20, 20, 22, 22, 24, 25, 25, 26, 26, 26, 33, 33, 34, 36, 38, 41, 41, 42, 42, 42, 44, 44, 46, 46, 46, 49, 49, 50, 50, 52, 52, 54, 54, 56, 56, 57, 57, 65, 66, 69, 69, 69, 70, 70, 73, 74, 74, 74, 76, 76, 77, 77, 77, 81, 81, 82, 84, 84, 86, 86, 88, 89, 89, 90, 90, 90, 97, 97, 98, 98, 100, 102, 102, 104, 105, 105, 108, 108, 108, 113, 113, 114, 114, 116, 116, 118, 118, 120, 120, 121, 121]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [131354981368065]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 7
  | 6 => 171
  | 7 => 709
  | 8 => 444
  | 9 => 34
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdfa5ff6ddd0bebf8cddcce60aecd4247523b37c74c94543431e45c7c
  | 6, 0 => 0x51e879ee514faae6502a4fda4d4277424b75a2314a8dd7f64a711b0249c0e3674930ad1647c868bc4672b36545ad918843022ee242dc354840fb26de3ec8a76c3e160d243e0882273ace9a563ac85673399f4dc6350f6f5633a8cce330d770a330d6b87e308876ca2f0e6d822ef947922c0753bf295347c3286aad6027f2d48d269096d22573fb15256d75752317a2f922f8756722d9e7a020b041041fd8d8df1fbe25781f3b37751e47ad4c1d8181e61cd75ebc1c987c9b1c69db3519ea619418e11b6118cbeca01887bf7a14117f15133958aa1218736c10ffe0071047f39b0dc6bd170d76975b0af560d70a30e8490763de5604fb2fa903eb20ac021622cf
  | 6, 1 => 0xb5571b24b502911caf7a5ab7af021d8badf4fb33aab5b9deaa090661a9ebb906a8f2e516a8634f6ca7d4409fa769a29ea5d2a7a0a53da51aa32cb3b6a29857b1a04fce4b9f4c76519e9dfdb49d5af4d39c7b1a119b46e66195ce7974958fbad9955b17c0934ba426915a94a691036fc3901154378c35f2548bb76d2f871dc5a0848736228320cc3b82abd88f82a0f9cd7c5e077378d9994e76c941987496c2267433a9846efa4a426dff68176c00fbea6ab2b2c16a888243692f9faa67e276db6683ff1465a83da264cdd19962b1535460f2a85c5f3b0ca25ce4b8a95cb52d155b78649d591270ca58ac7270582f2363561aecd555f1f0d752e09ce6525ccf4c
  | 6, 2 => 0xfe8c031bfc43ceb8fb51b32cf9a373d1f7d0ad87f770f45ff5b3abdcef44780dee0ccbf9ed2a5aadeb2535dee9f00abee9af56cae972ab12e71c7057e62fd34ce3c4dc0ee1786b7de0741cc8dfd7211bdf4d7901dded4cd4dbadddecd933261ed69912a9d4cd99bbd4b96a99d18ccaced0980d56cfce84edcf8e3b61ce7578adce29c403ccef6301ca544679c6b8c392c4bc4097c18d8179c001035dbe86de42bbc13e36baf658acb629c061
  | 7, 0 => 0x1827dd851825493f17d31bfb1776ef9717055526168978ae166030cc16174b9815ff762c15568145150a31071477a356146ac20b12f9988912c994d31246b2cf12373fbc11e6f51911cd8204118a793b114ef78110cee19b1092f7cb1044f7810fb609380fab1de90eee0ab80e150fb00dc19b8b0dba4b770d6fc8200d332b7f0c8c19630c86825f0c2bd6c40bfe21200bf8986a0b93d92c0b7620ce0a35e04f09ec8617097cea9c0975d7d2094abd0609380fd40932ec6307b4a9cb07a0402406702c4b064302cb059e45c50591c4670493437b0418bc7804107b1403ee26b5037ac1ba037872b2025a284c025823df0257a05d0249834b0197f01b0170ff49
  | 7, 1 => 0x2e39d5ce2df7d7e62d9f5eaf2d8393092d24b76a2d147ac22cc663a72c5edd722c211c172c0bc31d2bc41b672aaf75172a30658a29f5790029cd946028e7344628ab0abf289e289f26eefae12650a4c8261ad7fe258e4f9925774bad254d36b0247db3ba23f414232373e6c5235cde4d22b048502277646121d3c5fa21615dea20e3bb142099b225201b7f3d1ff62ddd1fec59ca1fba2ef91f10ff0b1ec5cdd51ec295651e9fb3b01e703cce1e47ad4c1d9019571cbdc7791cbc460c1c7d3ac11c5b8e121c1b4f211be51b771bd7173a1bcbd4961bb2d2541b02b2151acce0de1aa5aeb51a0290a419dea58d19a37236199a189d189dd8f1189aa444182e0b5d
  | 7, 2 => 0x46163cbf45cdce3645965fd04537fad1447d7961446036eb43edfb7e43e9c5e4438dfe46437aad9d434123f7432f07b1429c84fe424d1e51422a4e42418fb1e94163bf0d4131d7c84128b85840c25cdf407c882140438986400a96833fdd1e233f9b7e3c3eb2ee9e3e4b1ee13dcec4d33d69c5c33c67488a3c1464d73bf207ad3b7906cd3b0067963ae5085a39ef957239529d4538f7d04938ef14a4384523993838283137660ad536c21a1f3653a20c3556b9e034b169cd346bc05c335a973e3346cabc32d9ff1f32a63d72328181fc3219052f3182aaaf3178ab4730e893b330b6da9a3098491030004b782fb6127b2f2ce4cc2ea612b62ea2529b2e93880f
  | 7, 3 => 0x5f4a62c05f150e3e5f1483fd5e204cae5dfc1d035dd1ec855d81b6995d6442955ce027935cc9d68f5c886b395c283b275bf685265bf3cfaa5b672ffa5a2a5ac459a704a35987d0175956dee75948325b593f69f957dd024e56fee7b256d5a863566d1cd2561aecd55568822a547db12e5428944e53e2c52953d2b872539bc0925375fe3f534e456d52e09ce652cd7b65524136d651fcb45e5180ed0e5143c95d5084ad6250145d9c4e522df04dece3b94deb8f024d8909a54cdbd53a4cd6719a4ccd239a4cbe08404b738f9b4b6bad354b64881c4abd171449d092a149b43abe48e1b98147b34a91479cdda9474c930647429caa471cba9c470d96614622385e
  | 7, 4 => 0x7480cfe87473effc744af4ec725cb8017205036b71f2b97871d572e171c42e08719c77ad7197f39371840e1f714dbd0170e5e17270dea4ba704f65bd6f8e455f6f33a72b6eb8d1a76e7d88a06df643806dc0d0356c9e37b06c8a5b1b6bf038816bdbbe3f6b9f92f46b41f6b46a9aa4666a31dc946957fa7769201d3c68e0f9be68afb5526869f0f967e71fe96760805466f01cdb66a2d9a96629239b660f9d7e660b6b3d65977d3364e4a61b647e4f746407f08863d279b56376209262f6f4ae62e9a1cf62e7ccf76284f4e462636f97621bbf006171610a60d9316a60504ce8604f06f75feac0205fe579195fac0b8c5f9603775f7cfc4c5f62d8b45f5e4116
  | 7, 5 => 0x8c1f03558bdc0dc58b21d3018b1a20ba8b02c9b08af8dd748ae767608a9595e789ec62568976d094894e59f787e6404787624990875bae1686f3314986a89dff8694873c868e9052854d7a54852b067c84f9f0b984da77928496e31e842b7a7b83d55b4e83b3d1098395fa128387904d835281a6831cc3928319bd6782af60f18291b9ea813648db80980f6f803172827fb9bcc77f480f877e18317f7e09bf007dc6c8fd7dc6b32f7d65569f7c7112d07bfdb00e7bad72457b92d5907b8ba6dd7ad98f1e7a31278c79e783ce79a9666b7911f3f07907e91678738a74784ff6f0782a745a77e9741d77d0a0647791900277322ee87696915a7570a54974960087
  | 7, 6 => 0xa21cc1b0a1c11182a15f104fa13bc272a0801229a06a4b90a0537a379ef5815a9ebf4db09e8729b19e77ac619df28d6e9dede79d9d7fe0ee9d1992669cdffcc09cdea3709cdcc2dd9c744ad69b71092a9b20331f9b02a3d69a5a1d339a4a44089a3e622d9999bf879982f66d995bc4f1993a63059922bece98ca8f1098c3f1fe98640f4297047a5c9687521c9651628e964f252a961fefa2960465df95a3c70c954b170693fe1ecf93c53f139313eb4992a8f0ed925d84109240c04192165aca920424a6918dd91491549cab90cc33c78ff1716e8ebc7cd48e4a8ecf8e112fb38df3f5888dab6a4f8da15e9c8d40c8638c91624e8c64859f8c4fa5918c384a36
  | 7, 7 => 0xbb561c00bb2066aaba4d7e8eba403d0eba23614bb99abf9ab9928ce5b8bc00e9b8656707b81c342fb7a1f54db78b9c06b76fe95bb71db5a8b7156339b607912cb5e44287b55bb435b538a613b4557887b3823670b3727b49b33801d5b2da7db1b17be717b1629753b0fb069db096b845b07dc9feb07990e8b06b73f1afa095e0ad89a750ad62c5d4acb8afd5acab0d94ac52b293ac34a959abcd6bedab5fa395ab00f988a9ebb906a9d98de9a9a5ec08a999d69aa961a72ba89574a1a86f5cd3a852ecffa830e477a7b93994a7a7a77fa783613da75ee906a5c41861a504988ca4497af1a4424806a41206c1a3341c68a2d4b0bba29e7d11a2853630a259bfcf
  | 7, 8 => 0xd30007ded2a0df49d1ad720ed17678aed163e895d0d7dc28d038a7d8cfe92d4dcf9b1b1bcec3076cce2a00c4cdd61c36cd97494dcd88a925ccf20270cca3d347cc6abd50cc162d52cc1419cbcb6b50e3caaf67a4ca9be243ca7d8983ca70cbecc9e8694bc74d9a5bc6e6ed8ac6af9efbc671ebdfc60939eac4e0a1a8c4bb23d1c4198dc8c3e3d4c8c383e6bfc32a6d77c31dbbbfc306fc89c2f39bfdc284d85dc1ef4465c1d4f210c1b5437ec18604b2c16ad9ffc0af06f6c0584cebc04b40b8c038cd43c01e00cebfc77b96bf365e0bbee998a2be9b0e1abe629665be20855cbdd75284bdcf4317bda6d551bd30644abcc14c03bc6501cbbbb48170bb6acb67
  | 7, 9 => 0xecd69f88ec951fcaeba35667eb2cbdddeb1c1147eafa1bbceac15222ea86bbdde9aa969be8cec284e85b619de806f20be7e61875e7289e1ce71b1331e6f19e3ce69c1567e6036a68e5f53b92e57930bde514bc35e505ec6ae4d793fbe4d3fea7e4cb9d88e40f66dfe3fe676ce2bfab52e2279065e1bcb766e1843e2ce13ccbade123dac1e0466f40e03e74cee0277a65ddfeff31dd048cfddcf1666fdceeb0f3dcd1d953dc88a67bdc3e8f5edbe5464adbc5d904db3d6d18db2d59dedb15adefdaba549bd9a7e5f3d8ac235ad8aaf65bd85bfd9ed83a4ea8d692fa7dd5dac71ad5cf099fd5723b89d46da0e1d45b1f47d411c3f9d40d082cd3e51f19d3b024eb
  | 7, 10 => 0xfd5d7a22fd1a809ffcc303c7fcb3e131fc7a2c85fc699d43fbcc9c31fbaa49f4fb763187fb513cadfb3a3182fb3a1353fb244aa9fae8c4a6fae26517fab290fcfa7ade33fa6baccef9deadd5f9799142f923a70bf88a6de2f85b70cff7deb805f7aedcd5f778a92bf75f624af75b0221f74c6068f6abdb76f6393c69f616136bf5b61788f5961e58f55246cef52da651f4dc82a0f417d57ff3e928d1f3862349f35e7998f35013a3f33cf071f338e274f2ec0243f1970a58f189779af0b53a11f0af8180f09c7637f09ba2f8eff40019ef7869e9ef0cfb42ef059ad2eee9fbcfee68a5ddee5d2287ee34038dee290872ee074154edd6913fedaa811fed4b5bdb
  | 7, 11 => 0xffd52eb8ff88cc0cff7ee44bfee34f13fedec560
  | 8, 0 => 0x220c733d2167a449214e365b20d8266620d3f0cc209f67771f598dcd1ec5cdd51e3e88b51dedaf2f1d29cf891cb620801c429a3b1b7a5e6c1b5837d81b23c1681afe2ed51a69146e1a53f0ab19adf713194af0fa19056fde18d249fc17cf3342165113781526407d14e4c638145035bd13172ba71240e4c812034bf411aa665d1121769f100673930ff450c10fd78a7a0fab1de90e6cd5970dcb36fc0d82bce40c5d09e50a7b81a90a39349c0a1fa6d609de22d109d68ccf08f35af208f1810d07fa4b25078c2302072f7f9a06e49bf7069910f8068a022604c063540449746d03b7b65302c61e3b029f3d03011ae94c00ebb03300ddf2a300cfb35b00274461
  | 8, 1 => 0x4ea4dd984e37e7e94e035e944dc826234d2508124cbd84ea4cbc900b4c197ce34a3e12424982a83a4747e7a84719203d466ebc01466966fb455186bb454ab35b4291700b4210a9cf416b83fa40fbaa5140bb7374404f1c0b3fff186a3fe11f963f0e5d7a3d5b38783c82caf53c5a87423c1a0eb13bfeaee53ac240543a93fdb63a2319be38e13390379bce5137839df3349376b73415ef4933c66001333a7a1732f7a6263194b8c5316461b030f503c12ee480802e5ad0f42e4d59812d8b3b7e2d85324f2d0125432b7606152b1fd48529bd37e2292cd5a02866c5e2284eb3042792145526babd89263c19f425b8ea7e258b0893254a64ef24582c8422a83ace
  | 8, 2 => 0x72aeaa78716e180b711983c96fe334a96def1a866ddf9bf86ce1db266ccba2d86c3fb0cc6bdfc9916aad1ab56a8882436a50845a6a2af34b69be7a48697b8d36696c7d4d686b79bd67fd978d67f4ec4c67d3e13b67c3833566a00faf6684927765a3f96a658d4dec6589e6d0657e3cb1653f8376640b0b2163edca6b63bac07e6322c2e662d2117961c4ca0961aab76f615fcb71611f4c9560de9ed760c1d61d5fe8db155f4393855f0070025ec858cd5ec4e5225df314645dd1ec855c09abb45b642e405abc8ed05ab1743c583b584c56f6dacc56e4d51855cccda355b56957547a381d52d9dbb352c7434050b290c54f47666b4f3dc68f4f23b3f54eee4c04
  | 8, 3 => 0x925f47ca916cbbed90bdf75290bb5efa9086ba0390222cbd9016997d8f7e85b78eb3789d8d8d8c8c8d4cd2328cf9d90f8c18df7f8b44b64e8af104c38abc432d8a59084f8978759b891d8b738836d17687d44ae68679d8ee863e8dca85096e7584a3647c84554d618245fc6c81a96b4a80761e008059a2527fdacc907fd0a08c7f07cb617e66cd0b7e29b6107ddf8e827cab5d887c6652a27c0430ef7be06ce07b560a617b34b1e67b0689127a72d5957a4a86af7a3f320a79eac4a4796de2c779413ee278b37b6277a3a0f8776da1b87703944876517f1f75b4b9f8757c98e9757993917506df3b744b2fc67433b9e773f2d574739aba4d737e3fee736600f4
  | 8, 4 => 0xb7fcef00b7df36a2b7bcff6cb6b87180b5f3d32ab5384203b458c049b38bd90ab1b9447eb09a4fd3b07988ffafe6373aafb0ccd5afa9f389ae13f666adfc068cac70e75eac0707d9ac040c56ac03c689ab8dad2dab8343f3ab2aaa4caaab0016a9dcb0daa900583aa8557bcba850758ba8249728a7d6ccb2a75b7a56a54897d8a4219285a2dc573ea1a54eb9a1227608a02f27be9fe86e8d9fdffdca9fc0af1e9f665d639d5ec7469d4346a79cbba7049b8539029b0997579a6fb1559a24df7599e605dd99a889eb9980045f98a02c33988a940b972a67f6971b78fa96ebd01496bfd52d9684ea8295f6170295beaa369575775e9307f08792eddded92e0a5cc
  | 8, 5 => 0xdf424ec7df333469deea97d0ded08536de821b03de2370f6de19c3cddd4a2e57dcdb46dbdcae7700dc69614cdb22e5a3da5a1057da3e4308d980a4dad964576dd92f797bd8a058a1d83ae811d744e4e4d7202886d6d9413cd6860126d63dc9fbd5ee8211d5a17579d5785759d5459bb7d3360f72d303e22ad2ef6187d0cad57cd002742ecfb5aa39cf7e006ace866d25cb9ed109c926dd4dc88e04d1c86d8e74c76bee69c423cc4ac401c7bcc3c94e1ec35c2706c31a71ffc01f313fbffa6377bf64b0b0bf043721bed0b30abe46a967be3cff8dbe33af47bdb80d55bdadf2e6bd9dfabbbcb2b5c1bbbd219dba7e2584ba6412eaba5dd02cb917cd8fb91526dd
  | 8, 6 => 0xff42f187ff369139fdcbb131fce1f787fcdb4e29fc481500fb8c9ad2fb443382fae5a5edfa15893bf96765a9f93689f3f9305a69f7705476f616136bf5fca222f584cf2cf50052a3f4a87c20f4611a7ff2d80fa1f1ba713ef1551f9cf0c94cbff0a5c57bf052dbb8efe3c371ef8f5aa1eed3e918ed529dd5ec02065ceb9a0147eb6e52dfea37daa7e9c11186e98d012ee98519f3e980cfd8e970ad47e955a311e90c618ae8ed1c5be85b1d81e8509b6ce815afe5e6666fb2e646e807e5b9d19ce5b3348ae5039f0ae4ee52bee48b24f7e39c45fae2b31bb3e26d1c3ae2699555e1daa23be1b418c1dfe85ed1df752a01
  | 9, 0 => 0xfbb07c3ff1b3c92fe4dbbbecddcd7784cd087d4bcbc2a3a1c56e85b2be137c31b777c4cfb398956eb2f317faac905a35a11191f49222e77085e9baae7be7163e6aa615615c4f4d0e586cdc5d4d8b8bdc4772ad2b4328eb013dd5d1c13d421e4436c21e23343d60ba30be63352eaf12402a92cbe415d59321120d0f3e11f2fca40f8bd8ba0c51f0e9
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfcfcccccfcfcccccfcfc8888fcfc8888ffaacc88ffaacc88ffaa8888ffaa8888ccccccccccccccccccccccccccccccccffffffff00000000ffffffff00000000ffaacc88ffaacc88ffaacc88ffaacc88f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccccccccccccccc0000cccc0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xffff0000ffff0000ffff0000ffff0000f0a0f0a0f0a0f0a0f0a0a0a0f0a0a0a0cc88cc88cc88cc88cc888888cc888888ffaacc88ffaacc88ffaa0000ffaa0000ff00ff00ff00ff00ff000000ff000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 2 => 0xff00cc00ff00cc00ff00cc00ff00cc00ffaa0000ffaa0000ffaa0000ffaa000033773377337733773377337733773377cc33cc33cc33cc33cc33cc33cc33cc33ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0cccccccccccccccccccc8888cccc8888ffaaffaa00000000ffaaaaaa00000000
  | 0, 3 => 0x3333000033330000777700007777ffaaffaaffaaffaaffaa0000ffaa0000cc88cc88cc88cc88cc88cc88cc88cc880000ffff0000ffff0000ffff0000ffffffaaffaa00000000ffaaffaa00000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ffffffffffffffffaaaaaaaaaaaaaaaaffffccccffffccccffffccccffffcccc
  | 0, 4 => 0xffa0ffa0ffa0ffa0ffa0a0a0ffa0a0a0ffff0000ffff0000ffaa0000ffaa0000ff00ff00ff00ff00aa00aa00aa00aa00ffaaffaaffaaffaaffaaaaaaffaaaaaaaa00aa00aa00aa00aa00aa00aa00aa00ffffffffffffffffffff0000ffff000000550055005500550055ffff0055ffff0ff00ff00ff00ff00ff00ff00ff00ff0
  | 0, 5 => 0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a555005500550055005500000055000000ffffccccffffccccffff8888ffff8888ffaaffaaffaaffaaffaaffaaffaaffaaf0f0f0f0f0f0f0f0f0f0f0f0f0f0000000ff00ff00ff00ff00ffffff00ffffff00000000ffffffff00000000ffffffff00003333000033330000333300003333
  | 0, 6 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8fafafafafafafafafafafafafafafafaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a055555555555555555555555555555555aa55aa55aa55aa55aa55aa55aa55aa55ff00ff00ff00ff00ff008800ff008800ffffffffc0c0c0c0ffffffffc0c0c0c0
  | 0, 7 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0eeeeeeee00000000eeeeeeee00000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee88888888888888888888888888888888ff00ff00ff00ff00ff00aa00ff00aa00ffffffff00000000eeeeeeee00000000cccccccccccccccc8888888888888888
  | 0, 8 => 0xffffffff00000000ffffaaaa00000000f00ff00ff00ff00ff00ff00ff00ff00ffc00fc00fc00fc00fc00fc00fc00fc00a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8fcfcfcfc00000000fcfcfcfc000000003333333333333333333333333333333300ff00ff00ff00ff00ff00ff00ff00fffca8fca8fca8fca8fca8fca8fca8fca8
  | 0, 9 => 0xf000f000f000f000f000f000f000f000ffff0f0fffff0f0fffff0f0fffff0f0ffc00fc00fc00fc00fc000000fc000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ff00ff00f000f000ff000000f00000000f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ffff0fff000000000fff0f0f000000000aa00aa00aa00aa00aa000000aa000000
  | 0, 10 => 0xff00cc00ff00cc00ff008800ff008800ffccffccffccffccffccccccffcccccccc00cc00cc00cc00cc000000cc000000ffff8888ffff8888ffff8888ffff8888ffa0ffa000000000ffa0ffa000000000ffee0000ffee0000ffee0000ffee0000fff0fff000000000fff0fff000000000fff00000fff00000fff00000fff00000
  | 0, 11 => 0xffffc0c0ffffc0c0ffffc0c0ffffc0c000550055005500550055555500555555c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ff88ff88ff88ff88ff880000ff880000ffffffff00000000fffff0f000000000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ff00ff00ff00ff00ff00a000ff00a000fffafffa00000000fffafffa00000000
  | 0, 12 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000fcfc0000fcfc0000fcfc0000fcfc0000ff88ff88ff88ff88ff888888ff888888ff00ff00f000f000ff00ff00f000f000f0f0f0f0f0f00000f0f0f0f0f0f0000099999999999999999999999999999999ffffffff88888888ffffffff88888888aaffaaffaaffaaffaaffffffaaffffff
  | 0, 13 => 0xffffffffffffffffffaaffaaffaaffaafcfcfcfcfcfcfcfcfcfc0000fcfc0000fff0fff0fff0fff0fff0f0f0fff0f0f0f000f000f000f000f0000000f0000000ffa0ffa0ffa0ffa0ffa00000ffa00000ffffccccffffccccffff00ccffff00cc00ff00ff00ff00ff00ff55ff00ff55ffffffcc00ffffcc00ffffcc00ffffcc00
  | 0, 14 => 0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0f0f0f0f0f0f0f000f0f0f0f0f0f0f000fff0fff0fff0fff0aaa0aaa0aaa0aaa0fff0fff0fff0fff0fff0fff0fff0fff033223322332233223322332233223322fffffffff0f0f0f0ffff0000f0f00000ff00ff00ff00ff00ff00cc00ff00cc00ffffffffffffffff00ff00ff00ff00ff
  | 0, 15 => 0xcccccccccccccccc00cc00cc00cc00ccf0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0ffffffff0a0a0a0affffffff0a0a0a0affffaaaaffffaaaaffffaaaaffffaaaaffffffffffffffffffffaaaaffffaaaaffffffffffffffff00f000f000f000f0aaffaaffaaffaaffaaffaaffaaffaaff
  | 1, 0 => 0xffffffffffffffff333333333333333355005500550055005500550055005500cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cfffa0000fffa0000fffa0000fffa000000000000000000000000ffff0000ffffffffffffffffffff3300330033003300ffffffffccccccccffff0000cccc0000
  | 1, 1 => 0xcccccc88cccccc88cccccc88cccccc88ffff0000ffff0000ffff5555ffff5555fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fffafffafffafffafffafffafffafffa00000000000000005555555555555555ffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00ffffffffffffffff3030303030303030
  | 1, 2 => 0xffff0000f0f00000ffff0000f0f00000ffffffffff00ff00ffff0000ff0000000000777700007777000077770000777700000000fcfcfcfc00000000fcfcfcfcffaaffaaf0a0f0a0ffaaffaaf0a0f0a005050505050505050505050505050505f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0005f005f005f005f005f005f005f005f
  | 1, 3 => 0xff00ff00ff00ff003300330033003300ffffffffffffffff111111111111111100000000ffaaffaa00000000ffaaffaafeaafeaafeaafeaafeaafeaafeaafeaaffffffff11111111ffffffff111111111111111111111111111111111111111155555555555555555555000055550000fe00fe00fe00fe00fe00fe00fe00fe00
  | 1, 4 => 0xffaa0000ffaa0000ffaa0000ffaaffffffffffffffffaaffaaffaaffaaffffaaffaafaaafaaaffaaffaafaaafaaacccccccccc88cc88cccccccccc88cc8800000000000000000000555500005555ffffffff50505050ffffffff50505050f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a000550055005500550055005500550055
  | 1, 5 => 0xffffffffffffffff0033003300330033ffffffffffffffff005500550055005500ff00ff0fff0fff00ff00ff0fff0fffffffffffff00ff00ffffffffff00ff0003030303030303030303030303030303ffffffffffffffff8888888888888888fcccfcccfcccfcccfcccfcccfcccfcccffffffffffffffffaa00aa00aa00aa00
  | 1, 6 => 0xfcfc0000fcfc0000fcfc0000fcfcffffffffaaaaaaaaffffffffaaaaaaaaffffffaa00000000ffffffaa0000000007070707070707070707070707070707ffffffffffffffffffff00ffffff00ffffff0000ffff0f0fffff0000ffff0f0ffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 1, 7 => 0xfcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8ff00ff00ff00f000ff00ff00ff00f000ff22ff22ff22ff22ff22ff22ff22ff22ff0aff0aff0aff0aff0aff0aff0aff0aff00ff00ff00ff00a000a000a000a000ffffffffffffffff000f000f000f000feeeeeeeeeeeeeeeeeeee0000eeee0000ffffffffffffffffffffa0a0ffffa0a0
  | 1, 8 => 0xffff0055ffff0055ffff0055ffff0055fffffffffffffffff0f0a0a0f0f0a0a0ffffffffffffffffff00aa00ff00aa00ffffffff000f000fffffffff000f000fccddccddccddccddccddccddccddccdd00fc00fc00fc00fc00fc00fc00fc00fcff00ff00fc00fc00ff00ff00fc00fc00ffffffffffffffffffff8888ffff8888
  | 1, 9 => 0xffffffff00000000ffaaffaa0000000000000000000000000000ff000000ff000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0affffffff00550055ffffffff00550055ffffffff03030303ffffffff03030303ffffffffffffffffffffaa00ffffaa00aaaaaaaaaaaaaaaaaaaaffffaaaaffff0fff0fff0fff0fff0fff0fff0fff0fff
  | 1, 10 => 0xffffffffffffffff0a0a0a0a0a0a0a0affffffffffff0000ffffffffffff0000ffccffccffccffccffcc0000ffcc0000ffffff00ffffff00ffffaa00ffffaa00ffffffffffffffffa0a0a0a0a0a0a0a000000000fff0fff000000000fff0fff0afafafaf00000000afafafaf00000000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0
  | 1, 11 => 0xffff0303ffff0303ffff0303ffff0303f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ff00ee00ff00ee00ff00ee00ff00ee000000fff00000fff00000fff00000fff00000ffff0000f0f00000ffff0000f0f0ffaaffaaffaaffaaffaaff00ffaaff00fffffffff0f0c0c0fffffffff0f0c0c0ffffffffffffffff0000000000ff00ff
  | 1, 12 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0accffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccffffffffffffffffffffccccffffccccffffffffccccccccaaaaaaaa88888888ffffffffffffffff000000ff000000ffffeeffeeffeeffeeffeeffeeffeeffeeffffccccffffccccaaaa8888aaaa8888
  | 1, 13 => 0x8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffffffffff0f0f0f0aaaaaaaaa0a0a0a0ffffffffff00ff00ffffffffff000000a0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffff88ff88ff88ff88ff88ff88ff88ff88fff0fff0fff0fff0fff00000fff00000ffffffffff00ff00aaaaaaaaaa00aa00afafafafafafafafafafafafafafafaf
  | 1, 14 => 0xff00ff00ff00ff00ff00ffffff00ffffff00ff00ff00ff00ff00f000ff00f000000000000000000055ff55ff55ff55ffffffffffffffffff000000000f0f0f0fffffffffffffffff0000000033333333ffff0a0affff0a0affff0a0affff0a0aff00fc00ff00fc00ff00fc00ff00fc00f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0
  | 1, 15 => 0xff00ff00ff00ff00ff000000ff0000ffffffffffffffffeeeeeeeeeeeeeeee00770077007700770077007700770077ffffffffffffffff00aa00aa00aa00aaffff000fffff000fffff000fffff000ff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a000ff00ff00f000f000ff00ff00f000f000330033003300330033003300330033
  | 2, 0 => 0x777777770000000077777777ffff0000ffaa0000ffff0000ffaa0000ffffffff00cc00ccffffffff00cc00ccffffffffffffffff00cc00cc00cc00ccffffffffccccccccffffffffccccccccff00ff00ff00ff00ff00ff00ff000000fffffffffffffffffffff0f0fffff0f0000000003f3f3f3f000000003f3f3f3f
  | 2, 1 => 0xf000f000f000f000f000f000f000f00ffffffffffffffffffffffffffff0000ffccffccffccffccaa88aa88aa88aa88ff00ff33ff00ff33ff00ff33ff00ff33fffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffff00ffffff00aaaaaa00aaaaaa00000f000f000f000f000f000f000f000f
  | 2, 2 => 0xff00cc00ff00cc00ff00cc00ff00ccf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcff00ff00ff00cc00ff00ff00ff00cc0054545454545454545454545454545454ffeeffee00000000ffeeffee00000000ffffffffffffffff2222222222222222ffff00ccffff00ccffff00ccffff00ccff0fff0fff0fff0fff0fff0fff0fff0f
  | 2, 3 => 0xffa00000ffa00000ffa00000ffa0000000ff33ff00ff33ff00ff33ff00ff33ffffffffffffffffff03030303030303030000000000000000550055005500550000ff00ff00ff00ff55ff55ff55ff55ff00000000eeeeeeee00000000eeeeeeeeff00ff00fa00fa00ff00ff00fa00fa00abababababababababababababababab
  | 2, 4 => 0xaa00aa00aa00aa00aa00aa00aa00aaff00ff00ff0fff0fff00ff00ff0fff0fff03ff03ff03ff03ff03ff03ff03ff03faaafaaafaaafaaafaaafaaafaaafaaaffaaeeaaffaaeeaaffaaeeaaffaaeeaaffffffffffffffff000033330000333303ff03ff03ff03ff03ff03ff03ff03ff88ff88ff88ff88ff88ff88ff88ff88ff
  | 2, 5 => 0xeecceecceecceecceecceecceecceeccf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffaa00ffffaa00ffffaa00ffffaa0000000000000000005f5f5f5f5f5f5f5fcccccccccccccccccccccccc88888888ffffffffffffffffffffff00ffffff00eeeeeeeeeeeeeeeeeeeeaaaaeeeeaaaacccccccccccccccccc88cc88cc88cc88
  | 2, 6 => 0xffffffff0f0f0f0fffffffff0f0f0f0ffffff0f0fffff0f0fffff0f0fffff0f000000000555555550000000055555555000000000f0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeeefffcfffcfffcfffcfffcfffcfffcfffce0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
  | 2, 7 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c000000f0f00000f0f00000f0f00000f0fffffffffffffffffffffffffaaaaaaaa44444444444444444444444444444444ffffffaaffffffaaffffffaaffffffaa00000000333333330000000033333333eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeafffff000fffff000fffff000fffff000
  | 2, 8 => 0xff00f000ff00f000ff00f000ff00f000fefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0000000000000ffff000000000000ffffffffffffaa00aa00ffffffffaa00aa00f0f0f000f0f0f000f0f0f000f0f0f000ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0
  | 2, 9 => 0xfffffcfcfffffcfcfffffcfcfffffcfcf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffffff00ffffff00ffffff00ffffff00000000ff000000ff000000ff000000ffffff00ffffff00ffffff00ffffff00ffee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaa
  | 2, 10 => 0x5555000055550000555500005555eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00ff00aa00ff00aa00ff00aa00ff00aa00ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaff00ff00aa00aa00ff00ff00aa00aa00
  | 2, 11 => 0xf0f0f0f0f000f000f0f0f0f0f000f000ff00ff00cc00cc00ff00ff00cc00cc0050505050505050505050505050505050ffffffffffffff00ffffffffffffff00ffffffff00ff00ffffffffff00ff00ff22222222222222222222222222222222fffffffff000f000fffffffff000f0000000000000ff00ff0000000000ff00ff
  | 2, 12 => 0xfaf0faf0faf0faf0faf0faf0faf0faf0ffffeeeeffffeeeeffffeeeeffffeeeeecececececececececececececececec30303030303030303030303030303030ffffa0a0ffffa0a0ffffa0a0ffffa0a033003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0fa00fa00fa00fa00fa00fa00fa00fa00
  | 2, 13 => 0xfffffffffffff0f0fffffffffffff0f0ffffffffa0a0a0a0ffffffffa0a0a0a0ff00ff00ff000000ff00ff00ff000000fffffffffcfcfcfcfffffffffcfcfcfc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x3c200e028014080f0703400a04060080a0050202c1409002810100701001408060101400a040180802005
  | 6, 0, 0 => 0x203c48020288d8080f058480a006020880602028018080f01014002160203c0a001004d8080801014001f60203c3c1a028018081a0e800381360203c341d0c8018361a02800381360786c34050c801808180582804006020602e020080180816010002a1360203c04140004d8080f0404822006
  | 6, 0, 1 => 0x202c0405000a181e10058080a0060203c161a028018082d160080a006078780405000a58080f058081a006078200411000a58080f058ac0a006078080a00150a58080f0f0083a0060203c4802028018080f0580822006020200401000a18080f138080a0060786c3c0202801808260101400256
  | 6, 0, 2 => 0x78200439000e1808160107432006020583a001b84d8080f0d0d8001360203c1635028d18081804008023360203c16020e80181e1b058080a0060203c04051904d8080f188080a0061803c16020280181e1a0e800521360203c10051784d8080f01014002e60786c341d0004d8080f120380a006
  | 6, 0, 3 => 0x78208602000e18081805808004260203c1605198dd808160d07400136020600401001058082d04014003760d85834050004d8080f200fc001360782c043e028018080f120080a3d60202c04090280180822078683a0060203c16021e0ed8440f0d8680a0060206074020280180818058080a336
  | 6, 0, 4 => 0x203c0405198b988e0f04008220060203c4802029218080f05800843762383c10120280182c020e800521360203c7402088018080f0d074461360203c4802028cd8080f23014001360d858041d0004d8080f1d0480a0060203c3c02028018080f228fc881360203c0405000a98080f1d01400376
  | 6, 0, 5 => 0x203c1602029118080f268080a0060203c164c028018080f258080a0062383c160202801808181600802006078e80405000a581e0b01014662960203c160e0280185a0801014002960203c4802001098080f0e800941360203c160a1f8018080f058080a0060786c0a002504d81e49058080a006
  | 6, 0, 6 => 0x20601001000dd8080f0d07466136020b4ae02028018080f2b8080a0060786c34051984d8080f2b008aa0060215062020280181e530d0140013602148041d0004d8080f0f0080a336289409e050004d8080f04008223360203c0405198a98084e058140037602088100a0480181e0b0100084296
  | 6, 0, 7 => 0x20604802028018080f01014005e60794416020280181e1b0d000841360203c105d0004d8082d0402804006020601605000dd8080f1d0080a0060203cb802028018b60f058080a0060203cb41d0004d8080f01044004160203c3c02001098080f2c8080a0060796034050004d8080f01000842a6
  | 6, 0, 8 => 0x2020cc02000e18080f328080a006021501602028018081601074661360c02c0405000a581e08010f8003860782c86020280181e6431814001360203c4805000dd830080100400296020601602008018080f04008c41363083c16020280188e0f1d0080a0060203c0405300018085f058080a006
  | 6, 0, 9 => 0x20600405000a98086a01014004160203c8a02000e18080f1d0080a3360203c0405001a58084e058080a006021a01602028018b60f0419c0a0060782c0a001b8a58082d040080a3360794434050004d808160101400256078902002028018080f120081a0060203c5802088018080f0d0002a136
  | 6, 0, 10 => 0x80f0f014003760203c1011000dd8080f028006e2a60203c74020010980818041b8040060203c1602199098082d01014004160203cda6c028018080f358080a006020603c020280181e240101400296
  | 7, 0, 0 => 0x203ce84f0010826e04079140a001b84dc0822078b0040519b8101e2c01000e61370203ce4080101400e041103ce20202801c080f01000847020b8101e6d058080a0070208810020280050e0f0410c04051984dc080f010683a0009b8101e0b010147e007020881e080d01400e04079bc040500095c00040c02c040500303c58020010852137
  | 7, 0, 1 => 0x203c04053c000e0e040782c046702801c080f3b814003709b8108a020280038137180881e080101400e040781432001b905cc20f01014004109b8101000210dc3813702058101a0280026e040791404050c801c080f041d80a0009b810440f320080a00707820043c1d8a426e04078200a001b9c1c080f0406400421bb8101e080101400757
  | 7, 0, 2 => 0x2020143f0007026e043b8080a000e04dc087b078e804050038101e080500800387020080a190010438e041682004050c801c082207820041d003810f40f04014003770203c100a1f86400e04078080a780004dc08080101400700e38100a001b904381371103c36080101400e04078080a00209e5c08080106400420e381058160101466137
  | 7, 0, 3 => 0x205810020e80026e041103c580200109c080f018080a0009b8101e0b01014008270203c10020010902e041103c1035028d1c1e08028cc6e2909b810f40f040480a0070782086020010826e1b0b02004050004dc080f4002004050038101e0202800827f70203cfc05001f426e000203c1605000dd8106601014002909b9f01e08028006e137
  | 7, 0, 4 => 0x203c10020010910e0801014661c1484dc2c0801014002909b8101e17028006e1370782004004390852e040c0881002028cdc1e08010f07c3b09b810f40f04008220070782004050020852e0f0101466861484dc1e4301014004109b8101e0842801081370782004050c8cc52e04078e804050c801c080f3a02c0405003811062c0101400137
  | 7, 0, 5 => 0x22381e080101400e04078b004000a84dc080f4693c0a0009b8101e8a0122432007020881e08010f076e041605804002104dc080f0b8080a190038101e080d014001370203c1005000946ee04079dc34050004dc080f460680a0009b800080f120080a0060782004050022c52e042a0080a002084dc080f45224003709b8101e0b0101400237
  | 7, 0, 6 => 0x203c10050012826e04280b004050004dc080801014009509b8101e08029106e1371103c10021f01400e0f040080a004a04dc080f498080a0009b8101e08028d1241370202004050009438e040782122050004dc080f01014009009b8104408010240a0070203c1005008006ee044500912000e04dc080f160091e0009b91c1e080101432007
  | 7, 0, 7 => 0x206044080100084e0407820043b4d04dc1e0801014007014b8101e08058080a3370203c1002028cd32e041103c1005198ddc1e05000dc822909b8101e9801014001370782004190010852e04040080a440e04dc0897040080a3309b83c8a0202800521370202098050007026e0407a58100202801c1e51160080a0009b83c1000210dc52137
  | 7, 0, 8 => 0x203c040519a8026e040782004050027dc080f040080a004f38080a0020870521370206044020280082e043d03c160202801c1e2c01014009d09b83c100a1f80052137020881e02028cd0ce0f3b8080a001484dc1e0202864004114b8101e081d0080a0070203c58021190826e0407a7004050004dc100200108382909ba6c1e080101400137
  | 7, 0, 9 => 0x20b00a001b87026e0407aa404890004dc080f058080a890038101e0801001504270202004050029c26e04078b00a19000ddc0826040080a190038101e08010154c0070203d4a020280026e000782c0405000a58080f16009480009b8101e080101400a370203c16022781400e7a078200405000a5d440f040080a0009b8101e085081400137
  | 7, 0, 10 => 0x20881e450101400e04078200405002bdc1e8a01224002909b8101e2c0101400ae70203c0405002b426e0f0b8080a001484dc080f0402c0400213810cc450101400137020881e08001086ee04160080a1900071c089704008004209b8101e020280150417560101e0b0101400e0407820040519a1dc080f040fc00ab09b8101e020280154417
  | 7, 0, 11 => 0x202014661f80026e040780800425004dc080f05808d8050038101002028016e1375b0101e0b0101400e040780866422084dc080f058080a010038101e0b01014004175a83c58020280026e041103c0a001b905c080f0401400b409b83c1002028004a297022cc1e020280082e045902004050004dc089701014004109bac41e085801400137
  | 7, 0, 12 => 0x203c10020280176e04078200405002e9c080f0400972050038101e2c0d014320070203c1602028007ae0f040080a441484dc080f4502c04050038101e08010f000387078209805000a426e045c03c100202801c082207820143f003810440f3b8080a007078b086020280026e0f040080a01000a5c080f3a0680a0009b8101e080101470337
  | 7, 0, 13 => 0x23001e080101400e042802004050c801c0004078080a001530101e02028010e4170203c1002028017ee04078080a0057281c440f040080a3314b83ca208028006e137020881e3a0101400e04280200a001b84dc08220782c040519b810581a02800381370203d7c020280026e0407af404002104dc080f01014f03309b8101ebc028006e137
  | 7, 0, 14 => 0x203c58020e86400e04078218a0202801c581b01014001c09b91c440f040080a0076203c10020280026e041103d140244801ca20801014001c09b83c581b01014320070203c581d000dc26e000203c3c02028018080f16009860009b83ca20801014320070203c04050030826e0407b0404050004dc000407820041100303c581b028006e137
  | 7, 0, 15 => 0x3c361a0280026c04078b004053c04dc080f058080a0019b83c10021c814320070203c14451f80026e040791404050004dc080f3a01400c809b83c580202864002970203c581e0101400e0407814003738105c080f01014003820b81058020e800381370203c101a028cc26e046382004050004dc080f040098c0500383c5805000dc52137
  | 7, 1, 0 => 0x203cc802028cc26e0407820040564801c080202800e0410e38101e742781432007000101e1a0e80026c041103c100202911c08220782c04002139841e08028006e137079dca6020280026e040419804052204dc580202800382909b8101e020021884137020881e082601400e040c088580202801c080f011e0004209b8101e2c010150c137
  | 7, 1, 1 => 0x203c10050033426e040782c040500121c440f01014004114b83c360801014661376603c58020280026e040780986005004dc08080286400370e383c581b0d014001373082004050007026e300782004051984dc087427814001c09b8101e082d014001371103c10020010852ecb0782004050004dc08ca0782004050038101e0b1a8080a007
  | 7, 1, 2 => 0x786c044f0280026e0f0410c0a001b84dc080f04068004209b8101e0801001a64270203c480b0101400e0f160680a001484dc1e080101400d209b83c1005688006e1370203c10d00280026e040790004050004dc1ecf040080a190038101e080101400ce70203c10020e8cc26e04078680a890004dc084e110200a001bb8101e2c0d07400137
  | 7, 1, 3 => 0x280200405000a426e08218080a000e04dc1e2c0d8083a0009b8101e1a02800821370203c044f0e80026e0f0410c04050c801c080f0101400d320b8101e2c010cc841375103c1002028cc26e042a0200a001b84dc08d40782004050038101e2c058080a007021e81e3a0101400e041103c5805000ddc080f01014f0a009b8112e2c0101400137
  | 7, 1, 4 => 0x78b0041d000a426e0407820dc0202801c1e1b04008004209b9e88e0f040080a0070202004050037026e04040080a006d84dc082c0b014003709b810440f6d0080a0076603c04050028026ed90782004050004dc080f228080a4409b8101e080101400d870203c1005000ddaeed60799004050004dc080f32008004209b8101ed5040080a007
  | 7, 1, 5 => 0x203c1002001093ee0f010140070208a5c080f01074004109b8101e2c010140087707820043e028cc26e0407820040500389c080f708083a0009b8101e08050fc881370203c100202801c0e0f0d8080a002084dc08df040080a0009b8101e2c6f014001371803c04050010426e041605804050c801c080f6e8080a0009b8101e1a0287400137
  | 7, 1, 6 => 0x203dd605000dc26e04078d40a342084dcb6220782004050038101eea040080a007020b41e080101400e0f0401432001b8a5c080f04008007309b8101e080101400e970203c10057439c26e0407809cc007284dc1e7427814002909b811c80f0400802007020881e2c0d01400e040419804051984dc080f040080a0071b8101e081a8d084137
  | 7, 1, 7 => 0x203c100219a1c84e04078080aa600105c080f0401400ef09b8101e080101400ee70203c100a0480026e0407820040519a09c082c0b0680a0009b82004050c800382970203c58020280070eed0203c160202801c080f0101400ec09b8101e2c0288c6e13702060100b0101400e08028006e1c1484dc0818110200a001bb8101e2c010d800137
  | 7, 1, 8 => 0x23c81005000dc26e041103c58020e801c087a0782004051eb8101e0802801543770203c043c1d90426e22078b0360202801c080f3b93c0a0009b8101ef101014001370203c10f00280026e0407b780a005004dc082c01014461c09b811c80f058080a0070203c160a0101400e2207944100202801c08eb01014001c09b8102c080101466137
  | 7, 1, 9 => 0x20200405002a038e044b8200a001b84dc08080101400aa0e38b0361601014001375883c10630280026e0f010f80a002084dca80801014002909b810106601000841371103c58020280052e0407958160202801c080f040080a007a3810be22040080a0070203c1005002a06ee0002058041d0004d81e08010f8004209b8101e080101400f37
  | 7, 1, 10 => 0x20881ef70101400e040780866862104dc080f040083233213984440f040080a007020881ef60101400e040791404051984dc080f160680a2309b810440f3a13c0a0070225c10020286400e040b0080a890004dc086601014004109b8101e080101400f570203c1033210dc26e0416058041d0004dc080f058080a001a38101e080581400377
  | 7, 1, 11 => 0x105a080101400c04078080a1900281c080f0101400414138101e08050fc661370203c0405003e426e0407820040045909c080f01014323320b810100219908381370205810020010826e040781400375004dc08181102004010038101e0801014667070203c0489003e026e0407820040021209c080f028cc6e4109b8b02c020280052137
  | 7, 1, 12 => 0x410ccc020280026e040c088160202801c00040782c040519b0101e08028010e3770203cc80a0280026e0407821f4050c801c1e2c0d8080a2309b810f40f040080a3370203c04050022c82e040101400a00e04dc080f1202004050038101ef70101400827020080a332087026e040b0080a002084dc080f010010e4220b8101e0b01014002a7
  | 7, 1, 13 => 0x203c8a020010826e04040080a0043871c08541102004050038101e0202801fa137078b00405118a426e04078080a0020bf1c0816010143a0009b8604408010140029707bac0405000a426e000203c7402028018440f0410c04050038101e2c0280094137023ec10020280026e30078b004050004dc080f160083a2309b8101e082781488137
  | 7, 1, 14 => 0x203c10027f00070e040100084410e04dc1e080101400aa14b8101e2c50814001370203c10020289466e04079dc04002104dc080f058080a001bb8101e020c800844170203d1402448cc26e04078200a001c0ddc080f0d01400a009b8101e1701014661370782004050027426e04078200400211c1c0897320080a0009b8101e00210dc82137
  | 7, 1, 15 => 0x203c04053c06400e0f040080a008004dc082c0101400a709b800080f05808004260203c100202800f2e040782c0405000edc08220782c0a001bb8118054040080a0070203c0a00430dc26e0407814f0001b84dc080f050fc004109b810f40f04008004270203c10020280466e04040080a001c071c1e080101400a814b810440f0101400ff7
  | 7, 2, 0 => 0x790c8a020280026f030799004050004dc080f040080a005738101e020e80140137020881f020101400e048083c160202801c086811020040500381004050021838137020080a780007026e040782024050c801c1e08010cc842909b83c100b01014002971103c1005000dc52e0f0d8080a005004dc087b078200411003810f40f0101400417
  | 7, 2, 1 => 0x203e18020280026e0407822160500429c1e2c010f80a0009b8101e0801014010970203c2e020010826e041103c58020288dc1e0202801402909b8101e0801044320070203c9e050042026e0f040080a008384dc082207bac040500383c040519904521370241858020280026e0427088100202801e0a0f01014004109b8101e020280083047
  | 7, 2, 2 => 0x202004050034c38f030203c160202801c1e0801014008714bc38080f058080a0070203c1002028021ae041605804051184dc080f16014663709b8101e080d014320070203c04050009482e0407820040500205c082c330080a0009b8101e0802801a63770782014431f80026e0407820040012909c08220789004050038101e0b010f00a007
  | 7, 2, 3 => 0x214858020280026e0f0d8200a001b84dc080f160080a0045b8101e0202910821370203cc8020286400e30078200a001b84dc082c01014661c09b8101e2c010010e4270203c98050010426e04078b0040500209c080f32014003709b8101e0202804004170203c10022210826e0407c400a008784dc08080d014001c09b8101e080101400887
  | 7, 2, 4 => 0x203c16020295400e041103c040500281c080f040083a190038101e0801014002a70d82004050007026e041103c040519905c600801014001c09b83c36080101432007078200405000e052e04078203a001b84dc080f04009860009b810440f04008664271803c10020286400e0f0100084411484dc086401014001c09b8101e0b0101400427
  | 7, 2, 5 => 0x20206a051a07026e0f0410c04052204dc080f1600832002138101f1501014001371103c16020280052e04078b000421b84dc080f160680a3309b8118e2c0101400137078080a00430a426e0f01014f0001484dc080f040080b1409b8101e1e040080a00707c4c58020280026e0407820040021449c080801074001c09b81222020280082137
  | 7, 2, 6 => 0x203e32020280026e0f2882004051984dd980f040080a0009b8101e2c2d014001370786c101a0280026e04078b0143f0004dc0818040080a00413810a00801014661370203c103c1d8dc26e04078080aa63c001c080f040080b1809b810580200108381370203c04050045c26e04078b00405001c1c080f8b014004109b8102c020280140137
  | 7, 2, 7 => 0x203c58d00280026e512802004050004dc1e080d014002909b8101e2c01074661370782004050034c52e0f040f80a001b84dc082207808004220b81010021e0ec381370203c58050033426e043d03c580202801c1e2c0d8080a3309b8101e0801014011c70203c101a0e80026e040782004050046dc081811020140200383c10020280234137
  | 7, 2, 8 => 0x203c040511a8026e04078080a009084dc080f01014012009b8101e0801014009970203c581a0010826e0f2c0b004050004dc08b307820040500383c5802028cc52137021de3e020280026e04041980a001b84dc1e08010f80a190038118e0202801401370206044170101400e0f288089e050004dc080f01014011e09b8101e0801014011d7
  | 7, 2, 9 => 0x20881e080901400e040781466861b84dc080f01014f12709b8101e0802864663770203e4c020280026e0407c9404050004dc080f3a13c0a3309b810440f01014008670203c1124028d026e0f0d820041d0004dc0822078080a780038101f2301014001370203c10020280244e040419804050c801c080f01014667020b820043e0280038137
  | 7, 2, 10 => 0x21d0a04f0280026e041103c100208801c1e0801074002909b810440f01014002a70203c10050022c6ee0f2882004002104dd62040782c040500380008180400802006020200a331b87026e040b0200a001b84dc080f040010e421bb810a00801000841370203c5802028004ae048083c106702801c080f0401400374138101e020280140137
  | 7, 2, 11 => 0x203c10029586400e0404008008721071c0822078205605003810440f0f0080a007024a81e0b0101400e0f288080a002084dc080f0400a520500383ce85127814001370203c10de0280026e040101466860e04dc085001014004109b8101e2c01014020070203c10029406400e04040080a1919871c1e2c0d808004209b8102c080101432007
  | 7, 2, 12 => 0x3c1035028d0521370786c041a0280026e04078200405004b1c08183d0200405003810100202801161c7
  | 8, 0, 0 => 0x203c103501014320080203c10029781400138000101e0200108821370203c580a0101400138020200405000cc381380203c0405000ec821380203c1035028006e1380203c100a010fc001380203c100297014001380203c10020280050138818101e08010146613807820040544800521386b010f60801014001380203c1005000cc6e138024b41e0801014001380203c0405000dc82138
  | 8, 0, 1 => 0x10440f058080a00707a2810020280052138000101e02028010c137990101e080101400138000101e02029e000137021e8440f040080a0080203c10021e000841380203c100202ba0001380203e62080101400138020206a0202800381380203c1002028cc8413807820040500104521380203c10a901014001380203c10029801400138021ec1e080101466138000101e080101400387
  | 8, 0, 2 => 0x20601e0801014661389b03c1002028005213856010440f040080a0080203c1002028026a1380203c107e0101400138818101e020280082138020b010020280038138020881e0801015120080203c58080101432008818101e0801000841380203c10020280268138000881e0801014002970203c5808028006e138020881e080113c0a008024cc1e0801014001380203c043c0280082138
  | 8, 0, 3 => 0x101e2c01014661375b010440f040080a0080203cde080101432008020881e080101402008020881e0801014004180203c04050010882138021ec1e020280082138000101e080d01400137000101e080101400d379b8101e08028006e1380203c100202802101380203c112401014001380203c104c0101400138021ec1e0801000841380203e200801014001380203c10025801400138
  | 8, 0, 4 => 0x20601e080100084138000101e080107400137024ec1e0801014001380203c100202802741380203c10029c81400138078206a020280052138000c01e080101400137020881e0801014003d86b0101e080101432008020881e8a040080a008024e01e080101400138000101e6401014001370203c58080d01400138078200405000cc521386b0101e08028006e1380203c10020481400138
  | 8, 0, 5 => 0x203c100202800e04180203c1002028fc661380203c1002028027c138078b010020280052138000101e2c010008413702020140202800381380203c580801074001389e8101e080101432008000101e081a814681370203c100a0101432008020601e020280082138078b036080101400138588101e0801014661380203c100a028006e1380203c1002028ce781380203c5802028006e138
  | 8, 0, 6 => 0x6b2c41e080101400138a08101e080101400138588101e0801000841380203c1085028006e138a00101e080101400138020200405000d0381380203c58020d01400138020881e081a8080a0080203c58021e014001380203c10029f814001380203ce8082781400138000101e08010f0761370203c1002028021e138020881e0801014003380203dc20801014001380203c1005000d06e138
  | 8, 0, 7 => 0x203c10020280124138020881e2c040080a0080203c58020280084138000101e080101400827000101e02028cd0c137021ec1e2c0101400138000101e0801014323370203c114601014001380203e8a080101400138000101e08028cc6e1370203c100202802881380203c1005000dd08138a18101e080101400138818101e2c01014001380203c1002a101400138588101e020280082138
  | 8, 0, 8 => 0x203c1005000ec6e138020200405000dc381380203c114701014001380203c100202864003780203ce8022781400138079d0a2080101400138020b02c080101400138021d0a00801014001380203c0405001064e1380203c04e602800821380782014020280052138000101e0801014008b70203c04051f80082138000101002028cc381370203ce8080101466138000101e08010010e427
  | 8, 0, 9 => 0x101e02028640041702060f608010140013800010100200108381370203ce80801000841380203c1002a501400138020200405000ec38138a48101e080101400138000101e080101400707000101e05000dc82137000101e080106400427078200405000d052138020601e2c0101400138a40101e0801014001380203c10020280156138000101e450101400137000101e08001086e137
  | 8, 0, 10 => 0x203c04050008c82138021381e08028006e1380203c1002a701400138020201466010140013800010f40f040080a007025341e0801014661380203c100202802981380203c103c028006e13800010040500104381370203c10020008c841380203ce80202800821380252c1e0801014001380203c58080101446138000101e08050fc001370203dd6080101400138000101e770101400137
  | 8, 0, 11 => 0x588101e2c01014001380203c100202a2466138818101e0801014320080203c100231814001380003c1002028cc52137818101e08028006e1380203cfc0202800821380203c100202801f013802020043c02800381380203c100227814661380253c1e08010140013800000080f058080a0060203d182c010140013802390440f040080a0080203c10021e01432008020881e08050080a008
  | 8, 0, 12 => 0x203c044f02a24001380203c100202864004280203c10020286400388021ec1e080101432008a88101e080101400138000101e080101400257020881e0801014003489b8101e0801014001380203c1005001086e1380203c11500101400138000101e8a0122400137021ec1e08028006e138560101e0801014661388181010020280038138588101e080501400138000101e170101400137
  | 8, 0, 13 => 0x308101e0801014001380203c10022780084138025341e020280082138000101e0801014881370203c5802028fc00138588112e080101400138000101e0826014001370203c100202801401380203c108d010140013802020040500108381385b0101e0801014661380203c1002028cc82138025341e080100084138000101e080101402007a90101e080101400138078200405000dc52138
  | 8, 0, 14 => 0x560101e020280082138020601e080101432008025541e080101400138aa0101e0801014001380203c04054480082138560101e080100084138020601e08028006e1380203c100202800fa13800010440f040080a3370003c040500104521370203c044f02800821380203c115301014001380003c100200108521370203d140801014661380203c14450101400138078200405000ec52138
  | 8, 0, 15 => 0x217c1e0801014001385b0101e0202800821380203c10020010ab4138ac8101e080101400138000101e2c0101432007020881e0801014003780203c100202802b01380203c100202802ae1386b2d81e0801014001385b0101e080100084138000101e2c028006e1370203c1002001088213858c0c1e0801014001380203c1002ab0140013807820043c0280052138024d81e080101466138
  | 8, 1, 0 => 0x7820040500108521380203c100202802ba1380203c103501014661383d83c100202800521380203c1002428140013800010440f0400800427ae0101e080101400138020881e08058080a0080203d14020280082138020881e0801014003b8ad8101e0801014001380203c1002028010c1380203c1002029e00013800010580202800381370203ce82c01014001380203d14080100084138
  | 8, 1, 1 => 0x203c10051f8006e138025841e080101400138020881e08010f00a008024d81e0202800821380203c116001014001380203c100a01014881385881010020280038138000101e2c0d014001370203c1002af81400138588101e080101432008024d81e08010008413807820043c1f0140013802404440f040080a00800010440f01014004170203c115e0101400138588101e08028006e138
  | 8, 1, 2 => 0x24ec1e2c01014001380203c10350100084138021501e0801014001380203c0405000cc82138025341e2c01014001380203c106401014001380003c581b01014001370c03c100202800521380202004051f8003813881810440f040080a00887010440f040080a0080258c1e0801014001380203c1002000cc841380203c580801014661380203c1002028fc320080203c100202802c4138
  | 8, 1, 3 => 0x101e080286400377001841e080101400137560101e2c0101400138000101e7427814001370203c1005740006e1380203c580202a2400138000101e0202800e0417588101e6401014001380003c58020280052137020881e0801014004280203c100a27814001380203c6a0202800821380203c100202801341380203c580227814001380203c100202802c8138000101e2c0107400137
  | 8, 1, 4 => 0x203c100202864008b80203c10020d014001385b0101e2c01014001380203c10050008c6e1380203c580202800821380203c1002b28140013800010100202864001c7021a01e0801014001380203ce80801014320080203c104f02800681380203dc22c0101400138000101005000dc381370203ce808028006e1380203c580801000841386b0101e0801014661380252c1e020280082138
  | 8, 1, 5 => 0x1058160101400137021e8f60f040080a0086b0101e020280082138024d81e2c01014001386b0101e08010008413800010a80801014001370782004051f8005213800010440f160080a0070203c580202874001380203d142c01014001380202004050008c381380203e2008028006e138025981e0801014001380203c100a0101466138021d010020280038138021381e080101400138
  | 8, 1, 6 => 0x3c1005000dc521370203c040500104fa13881ad81e080101400138b40101e0801014001380203c104f028006e1380203c1002028ceba138021e81e080101432008025341e0801014320080203c10027f014320080203c100a01000841380203c1002028019013858810440f040080a0080203c10350101468138025341e08028006e1380203c1002028cd0c1380203c11670101400138
  | 8, 1, 7 => 0x20881e08010147e008560101e08028006e1380002004050007052137079d010020280052138000103022040080a007000101eeb01014001370203c100a1a814001380203c5835010140013802020044f02800381380203c1005448006e1380003c100202864002970203c040500105ca1380203c100227814320080203c1005000ddce1380203c14020280082138024a8440f040080a008
  | 8, 1, 8 => 0xb50101e080101400138020601e0805008001385b0101e08028006e1380203c0405000d0821380203c1005000dc821380203c1002028640025856010100202800381380203c1005000de1e1380203c104501014001380782004050008c52138560101e08010143200802020040544800381380203c1002000d0841380203c116901014001380203c100202a2432008000101e2c0101446137
  | 8, 1, 9 => 0x203d14080101432008020601e1701014001385b010100202800381380203d1408028006e1380202004050010438138000101e080101400a870203c1002028cc6e138ad8101e0202800821380203cee0801014001385b0101e080101432008020881e080119c0a0080203d180801014001380203c04053c000821380203c10020286400418000101e080101400aa70782014430101400138
  | 8, 1, 10 => 0x203c10170101400138a683c10020280052138000101e020280140137024d81e08028006e138020881e74040080a0080203c10020010ac4138000101e02028cc82137020881e080101400828b58101e0801014001380203c110b01014320080222810020280038138000101e08010cc841370203c100202864010a8000101e08058080a00700010440f0401400377180101e080101400138
  | 8, 1, 11 => 0x203c10027301400138000101e0801014008770203c10020010ac81386b0101e2c01014001380203c580202801401380203c1002001086e13807820044f02800521380203c10021e01466138a90101e2c01014001380203d14080122400138020881e080101400238024d81e080101432008
  | 9, 0, 0 => 0x203c10020280066138024d81e08010140013800010440f040080a0070203d140801014001385b0101e0801014001380203c10020280082138560101e0801014001380203c100202a24001380003c100202800521370203c10022781400138025341e0801014001380203c1002028004613800010100202800381370203ce8080101400138000101e080101432007000101e08028006e137
  | 9, 0, 1 => 0x101e2c0101400137020601e0801014001380203c10020280084138021ec1e080101400138818101e0801014001380203c10021e01400138000101e020280082137000101e0801000841370203c100202800761380203c1002028006e138000101e0801014661370203c100202800681380203c100a01014001386b0101e0801014001380203c580801014001380203c10350101400138
  | 9, 0, 2 => 0x203c1002028fc00138588101e080101400138
  | 10, 0, 0 => 0x101e080101400137
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfffcf6fffdffbffffddaffffbf7fffe7b7ffeffdffffeed7fffdfbd7353dbd652fe75cde76bd65e5cfffffff80042087ffffff8000810fffcf6fffdffbffffddaffffbf7d7979c95f5f4f95e5f1695f5fcf17353dbd652fe75cdc601d65c0018ae737397f0dfe2b94ff3979eff
  | 0, 1 => 0xfff8007ffd4023ffd4807ffd28457979c95f5f4f95e5f1695f5fcf17353dbd652fe75cde76bd65e5cffff9edfffbff7fffeb00fffe508fa8fe47f43ff03ea35807f432807ffffffffffffffffffffffffffebcb0c0afa7a6caf2f020afaee59f51fc8fe87fe07d47fe0fe87fc0
  | 0, 2 => 0xfa8ce47f41ff03ea3dd07f43be07ffc003ffea011ffea403ffe94228cac2429ad018a32189429a1a30b349daea517ec2cd73aaea572d8fffffffffffffc002100000200057979c95f5f4f95e5f1695f5fcf17353dbd652fe75cde76bd65e5cfffffff80042087ffffff8000810
  | 0, 3 => 0x3090002004000022500004087ffffffffffffffffac03fff94217353dbd652fe75cde76bd65e5ce000fff00057fb80056ff0005af7ffffffc0021043ffffffc00040857979c95f5f4f95e5f1695f5fcf3fffffffffffffc57adfe72fbdfffff9edfffbff7ffffbb5ffff7ef
  | 0, 4 => 0xffaffd7febfff3febfad7febf9e7ffc003ffea011ffea403ffe9423ea3f91fd0ffc0c00adc0700bd81fffffffffffffffffffffffffffc003801c038603000a701c00f607ffffffffffffffffac03fff9420000000000000000029fe00035eeab41baa9502de2ad03baa9500fc
  | 0, 5 => 0x95a35d48ab90f2568bad48a8f1e1d463231a03c80751ac031a18403fff3dbfff7fefffff76bfffefdffffffffffffffffffffffffffffaf2f392bebe9f2bcbe2d2beb68c02b80dc05e007e0ae53fc05e6bfc000000fff7bef0000000fffefde0006120004008000044a0000810
  | 0, 6 => 0x50d0c6d414160d4341d2d414061ae6a7b7aca5fceb9bced7acbcb9fbdfeeeffffbffef7f9fefffffff0a4632115701e429145a1151e3c3a8c6463407900ea358063430806001c00e01c3018005380e007b03ea3f91fd0ffc0fa8f741fd0ef81ffffffc30573a7ffffffc307a34
  | 0, 7 => 0xc04302180a99030380821839126efbffe0010821bbfdffe000204315ce6e72fe1bfc57000072f0811bbeffffb7f7ffeeff7fffb7feff4450929494869d11485a9494973fd47f23fa1ff81f51ff83fa1ff03ffffff0008410ddfefff0001020b9a9edeb297f3a22d2b5292d2e7
  | 0, 8 => 0xffffffc0021043ffffffc000408552f9155abf48754bf1155abfc0fea3f91fd0ffc0fa8ffc1fd0ff818ae737397f0dfe2b94ff3979effffffffc0021043ffffffc0004085195848535a0314643128534346015c06e02f003f057003e02f007ffffffffffffffffffffffffffff
  | 0, 9 => 0xaa0f202b43e902a83e202b43f807ffc637ffeab17ffeae97ffe972fea3f91fd0ffc0fa8d601fd0ca01deff777fffdfff7bfcff7fffffffa8fe46b43f903ea35806b432802868636a0a0b06a1a0e96a0a030ffebff50008410ffafeb5000102180070038070c060000003800400
  | 0, 10 => 0xfa8ce47f41ff03ea3dd07f43be07f6ffb7febffcffdbeed7febdf9d621391d402fc0588c601d40c001fff125fffb8d7fffb9b5fffb7efffaffd40021043febffd40004087ffc003ffea011ffea403ffe9423febff50008410ffafff50001021ff5000ffd28047fd2900ffd2508
  | 0, 11 => 0xfffc307ffde9b3fffc887fffb9600000000000000000000000000003010c08602a640c0e020860e449fdbfedffafff3ff6eb00ffae500ffffffc0021043ffffad400040857979c95f5f4f95e5f1695f5fcf3ea3f91fd0ffc0fa8fe81fd0fe01ffffff80042087ffffff8000810
  | 0, 12 => 0xaf2f392bebe9f2bcb4002beb2847ffc003ffea011ffea403ffe9423fb7fdbff5ffe7fedf76bff5efcff51fc8d687f207d47fe0d687f00af2f392beb4062bcbe2d2be968c332c494b6a634ecca62d4b6a4f9fffffff525a5b7fffffff52535ef8ae737397f0dfe2b94ff3979eff
  | 0, 13 => 0xffffffffffffffffffffffffffffffffffffffffffffac03fff9423febff5ffafffcffafeb5ffafe79541e405687d2055068005686500ffaffd7febfff3feb5807feb2847ffe7b7ffeffdffffac57fff94bc15c06e02f003f057003e02f007ffff9c8fffbfe47fffba0ffff7c8
  | 0, 14 => 0xffaffd7febfff3febffd7febffe57979c95f5f4b15e5f1695f5fc63febff5ffafffcc52adf472abdf9ff5ffaffd7ffe7fd7ffaffd7ffca32b090a6b40628c86250a6868c7ffffff5f5fcf9fffac035f59423ea3f91fd0ffc0fa8f741fd0ef81fffffffffffff82bc21f017c03f
  | 0, 15 => 0x5cd4f6f594bf9c11610a8096013d7bf9dd5fff4ff5eff17d5fffcfc14806402a003c052003402a0079ffffffa82c2c9fffffffa8288d3fffb9bffffc6ffffdefffffdffffffffffffffffffffffffffffffffffffffffffff052843402a80798ae737397f0dfe2b94ff3979eff
  | 1, 0 => 0xfffffffffffffe8ca7250a6a68c1d463231a03c80751ac031a184017353dbd652fe75cde76bd65e5cea1a18da8282c1a8683a5a8280c3fff8007ffd4023ffd4807ffd2840000000000000000053fc0006bdffffffffffffffa209c802909a01ffffffeb2d7fbfffeb00eb2e000
  | 1, 1 => 0x5cd4f6f594bf9d7379daf597973fffc003ffea011ffea403ffe9423febff5ffafffcffafff5ffafff9fffffffffffffffffffffffffff00000000000000ea148063410807f6ffb7febffcffdbffd7febff9d621391d402fc0588e741d40e581fffffffffffffd194e4a14d4d18
  | 1, 2 => 0xfff8006be94023ffd4806be92847fffffffa1ffa1fffac03fa19400001db40008e500008c9400090200000007ffbdf780000007fff7efffffffebebf9f3ffffffebebf9e084022200008002100c020000002bcbce4afafa7caf2f8b4afafe7800a005002800180280050028003
  | 1, 3 => 0xfa8fe47f43ff028827200a426807ffffffffffffe44128001210400000000fff7bef0000000fffefdffffffffffffffffffffffffffffffffffc2425043ffffffc2404881104000120200044020001200400ea31918d01e403a8d6018d0c201f51fc8fe87fe07d47fe0fe87fc0
  | 1, 4 => 0x7ff8002bfdc002b7f8002d7bffffffffffffff8af5bfce5f7bffffffffffffffffffffffffffffeb9a9edeb297f3ae6f3b5eb2f2e70000000000000000000000000007ffffff1a13ca1fffffff1a1a442bcbce4afafa7caf2f8b4afafe78000000000000000000000000000
  | 1, 5 => 0xfffffffffffffc04a105002a00c7ffffffffffffe0010800001000015c06e52f01bf057003e52f01fffffffffe87fe87fffffffe87fd00000000000000000000000000007ffffffffffffe88b4ad4a4b4b9ffb7fdbff5ffe7fedffebff5ffcffffffffffffffe0056e03805ec0
  | 1, 6 => 0x7ff8002bfdc002b7f8002d7bffffffee5fcb7fffffffee5e7bffffffff0008410fffffff0001020210088800020008403008000000fffffffffffffffff58fffff29ffffc003ffea317ffea403ffe972fffffffafafe7cfffffffafafe795e5e72430553a5797c5a4307a34
  | 1, 7 => 0xffffffffffffff15eb7f9cbef7ffd47f23fa1fc81f51ff83fa1fc03eebfb5fdaffd8fbaffd5fdaffb1f5bfcdfeaffe1fd6ffe5feaffc3fa8fe47f43ff02002b200802f007ffffffffffffe00b081400b000f77dffff6fefffddfc601f6fc811ffffffffffffffffff5afffff3c
  | 1, 8 => 0xfff8007ffd4023ffd4807ffd2847fffffffffffff5e5f9695f5fcf3ffffffffffffffa8ffc1fd0ff81ffffff802c209fffffff80288135cd4f6f594bf9d7379daf59797382b80dc05e007e0ae007c05e00ffea3f91fd0ffc0fa8ffc1fd0ff81fffffffffffffffffbb5ffff7ef
  | 1, 9 => 0xffffffc0021043ffffffc0004080000000000000000053800006b0143431b505058350d074b5050187ffffff80042087ffffff8000810ffffffc0021043ffffffc0004087ffffffffffffffffff83fffff2315ce6e72fe1bfc5729fe72f3dfeabe1bfa9782dfaaf83bfa9780ff
  | 1, 10 => 0xfffffffffffffd0161529416061ffffffffffa831fffffffffeb463fb7fdbff5ffe7fedd601ff5ca01ffffc8fffffe47ffffe0fffffc8fffffffffffffe14ab2d08aaf1e0000001ff4f7d80000001ff5dfb357cf7f0008410d5f2fff00010215e5e7257d7d3e5797c5a57d7f3c
  | 1, 11 => 0xfff8007ffd4023ffd4807ffd28457979c95f5f4f95e5f1695f5fcf3ea3f91fd0ffc0fa8ffc1fd0ff80000ffa00057fa00056fa0005af40007ff8002b9d0002b7f8002d1a7ffffffffffffffffff83fffff23ffffffafafe7cfffffffafafe79fffffffffffff8004200017c02f
  | 1, 12 => 0x4050829414060d0140529414061aefa7ffade5ffebbfceffadfcbfc11404a0250027045002a025004ffffffffffffffffffbb5ffff7effffffff596bfdf15eb7f9496d7bfffffffffffffe001087c00100dfffffffffffffffffffffffffffffff9edfffbff7e2bd2b5397d6ef
  | 1, 13 => 0x54d0d6d494969d5349dad494973fffffff5f5fcf98af5bfc45578f3fffffffd0ffd0ffffffffd0da210ae637117f01fc2b945f1179e3ffedff6ffd7ff9ffb7ffaffd7ff3ffd7febff5fff9ff5ac03ff59423fffffffd0ffd0c57adfe700bda1abe7bfb97f2dfeaf97ffb979eff
  | 1, 14 => 0xfa8fe47f43ff03ea3fffff43ffbfd47f23fa1ff81f51fd03fa1fc0000000000000003ff523f8ff427ffffffffffffff8004200282c0c3fffffffffffffc0021000a6a2847ffc417ffea317ffea697ffe972fea3f91fd0ffc0fa8ffc1fd0ff815e5e7257d7d3e5797c5a57d7f3c
  | 1, 15 => 0x5701b80bc00fc15c00000bc0047fffffffffffffbbfdfffedffbfc04802400a0018012001400a0031fffffffffffff82bc21f017c03ffff802fffd402fffd482fffd285d7979c95f5f4f95e5f1695f5fcf015c06e02a003c057003e02a0078024012005000c009000a0050018
  | 2, 0 => 0x2b6969200000002b6b2847ffc003ffea011ffea403ffe9423ffffff0258437fffffff025106ffffffffffffff822c215012c027fffffff596bfdffffffff597d7bfd47f23fa1ff81f51ff83fa1b403fffffffffffffffffeb5ffffe780000003cfa8c580000003cf85cb
  | 2, 1 => 0x5080c4540016014201d054000607fffffffffffffffffffffffb463fb7fdbff5ffe7c45adea725bdcff51fdafe87fe87d47feafe87fd0ffffffffffffffbdff7fbffffffd7979c95f5f4f90a5516845578f3ffff91fffffc8c57adc072fbd9000a005002800180280050028003
  | 2, 2 => 0x5701280bc00bc15c00a80bc017d7bf9dd5fff4ff5eff17d5fffcffea3f91fd0ffc0fa8ffc1fd0ff807518c8c680f201d46b00c686100ffffffc0021043ffffffc0004087fffffffffffff02519284153063ffe04bfff502ffff522bfff4a5ff5bfcdfeaffe1fd6ffe5feaffc3
  | 2, 3 => 0xffa8007fe94023fe94807fe928402b98dc05f007e0ae117c05e20fffffffffffffff0008400000800000000000000001d42900c68210005701b80bc00fcffd48fe3fd09f8000001eded7de0000001edfdbbfea3f91fd0ffc0fa8ffc1fd0ff818ae737397f0dfe2b94ff3979eff
  | 2, 4 => 0x5701b80bc00fc15c00f80bc01ffd47f23fabff87f51ff83fabff0fea3f91fd0ffc0fa8ffc1fd0ff81deff777fffdfff7bfcff7ffffffffffffffffffffffffffffffffffffffffffffffe0011928001204015c06e02f003f057003e02f007e8ae13729790dfa2b90bf29792ff
  | 2, 5 => 0xdcd7f6fd97bf9f737bfafd97f73d7979c8455c0795e5f16845478f3ffee01ffff188fff7bc1fff7f9000000000000003d6a9a5eeaa1c35cd4f6f594bf9d7379dad496973fffffffffffffffffff83fffff2377dffff6fefffddfeffff6ffdfeb9a9edeb297f3ae6f3b5eb2f2e7
  | 2, 6 => 0xffffffd416164fffffffd414469ffff9cbffff4f9ffff56bffffcf00000008d01a4000000008d0c20000000028280c1800000028280c3fffff6ffffffbffffffaffffff7fffffffedfdffffffffffedffbfffffffffffffffffffffffffffff1a4e72535753e469745a5357e3c
  | 2, 7 => 0xae0f302bc3e992b83e282bc3f9200006340000b060000a94000030fffffffffffffffffffff72fbdfe3108c8c2007200c46300c206000fffffffffffffffffffffffffff8000000534a0100000000534142335deeef6febffcd7e9fef6ffdfffffe40ffffd247fffd40fffff08
  | 2, 8 => 0xfa8f207f43e903ea3ea07f43f807ffffffffffffffffffffffffffffa3fd1ff0ffe4fe8ffe1ff0ffc800000000015f3800000000052e7ffffffdc039643ffffffdc00f6857979015f5f4915e5f1015f5fc23ffffffff5fff7fffffffff5ffefffffffffd7ffe7ffffffffd7ffc
  | 2, 9 => 0xfffffffffffffffffffffffffffd7958c95f5e0795e4f1695f4fcf3ffff91fffffc8fffffc1fffff90000037000001b800001f0000037fff81bfffd40ffffd48ffffd29fec43f23e81df81b11df83e81fb03fffffffffffffffffffffffffffffffffffffadfffffffffffbfff
  | 2, 10 => 0x4640000390000210000020006efbfffedfdfffbbfdfffedffbfffffeefffffbffffffbfffffffffffffffea057e87ffffffea07ad0fa8b807f43c603ea1ef07f41fe07fffffffffffffffffffffffffffffffffffffffffffffffffffffff51fc8b8072c07d47fe0b801ec0
  | 2, 11 => 0xaf2f392b43e942bcbe2d2b43f887d47f23a815f81f51ff83a81eb00a830808d01a402a0d0008d0c201fffffffffffec7fffffffffffd8ffffffc0be10ffffffffc0bc41fc091848415803102411284143063ffffffad0fe50fffffffad0fe2000000001780178000000017802f
  | 2, 12 => 0xef2fb93febeff3bcbe7d3febffe7fffffffffffffffffffffffffff77dffff6fefffddfeffff6ffdff46561214d680c5190c4a14d0d18fffb197fffc0f3ffdead7ffdf9e5105800521a00144031005203403fffff5ffffffcffffff5ffffff9d41f407e87de07507ce07e87fc0
  | 2, 13 => 0xfffffffffff9f3fffffffffff9e7fffffe455c879ffffffe45478f3ea3f91fd0d400fa8ffc1fd05a01fffffffffffffffffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc03671f01d883f000071f00007818003f060e01e060003f0600003300d9c6407620cce729c64e145ffffff00000007ffffff0000000f030007e0c1c03c0f9c07e0f84007871c00f1f0f81e1f0600f1fcf03300d9c6407620cc0001c640001806303181f04ee0180631818e5d
  | 0, 1 => 0xfff0007ffc0003ffc0007ffc0000007000001f03800000000003870000001c0007000000001c000001e06000fc183807818000fc18000f00fc07e03fe03c000007e0000007e71f38f9fefc1f9fe738f9fef83c00c007800600f0e020078e041e01f80fc07fc07807fe0fc07fc0
  | 0, 2 => 0xf000007e001c03c039c07e038407818003f060001e060003f060003fffffe3fff8fffff18fe3ff1efe066013e0d838e819f38be0df09dfffffffffffffc000000000000007871c00f1f0f81e000000f038703300d9c6407620cc0001c640001e07f83000000078180630000000
  | 0, 3 => 0xfc98003e274003fff8003ffff81fe0ff07ff3be060003f060000000001c000700000e701c00e100001fff0007fff8007fff0007ffff03fc180000003c0fff180000000007000001f038001f000001fc73fffffffffffffc0300c63031cbbffe06cfff83b17fff394ffff0a2
  | 0, 4 => 0xf00fc07e03fe73c000007e0070e7ff8003ffe0001e060003f060003c03f01f80ff80c0000c03001c81e07f83fc1ffcef818063fc18e5dc001800c0382030000300c007207fffffffffffffffe0003ffe00003f00f807c00620fcfffe07cfffffe03f0ffc03fe7f803f8ffc00fc
  | 0, 5 => 0x30c04672139c78c301c2721074f18072039003e0060000039000003ffc0d9fff0762fff0001fff0001e07f83fc1ffcef81ffe3fc1ffdd0f0e3801e3e1f03c3e0c01e000007f81fc0fe00fe1fffffc0fffffc000001fffffff0000001ffffffe001f930007c4e8000c6b0000f5d
  | 0, 6 => 0xf0f1c7fe1c1e0fc3c1f3fe1c06186001838c00ec0181ce438c1c2833cfee637bf8fdcf3f8f637bfefa000000000700e00000000000e1c3fce7e73f07d88ff3fce73f38d167e0df06f9c1c59f801f06f8398bc03f01f80ff80f000001f800001ffffff03000307ffffff0307020
  | 0, 7 => 0xc00300180018030380801838106678dbc000000199fcfdc000000300c606303e09dc030000303000199e36ffb3f3ffe67f3f7fb3feff0000000000000000000000000007807e03f01ff01e000183f003903fffffe0000000ccfe7ee000000019806ce3203b100000000000000
  | 0, 8 => 0xffffff80000003ffc0318000000007f03c00ff00601ff01c00ffc0c003801c00ff00000ff01c00ff00000000000700e00000000000e1c0fce3e000000003f3fce0000000799fe4c737f13be6631ac7363d743fc0fe07f007f0ff003e07f007e001c00e007f8e0007f80e007f9c
  | 0, 9 => 0xe000003e000003e000003f807ff8e3fffe0f07ffe0f9fffe030c003801c00ff000000001c0000001e1c7003c7c3e0787c1803c7f3cf00fc00003e003c0000000000007ff8fffffe0fc7ffe0fffffe038ffc3fe00000000ff0f8300000001800300180704060000001800000
  | 0, 10 => 0xf000007e001c03c000007e000007e67fb3fc9ffc5f99ce53fc9c288000001c0007000000001c000001ffe000fff80007ff8000fff8000f00fc000000003c03ff000000007e78003fce0001f9e0003fce0003fc3fe00000000ff0fff00000001fe0000ffc00007f80000ffc0000
  | 0, 11 => 0xfff0307ffc0183fff8087fff81007e01f00f800c41f9fe700f9c68bf0c7c63e300e1fc3e0e63e3e0c3e01f80fc07fc07800000fc00000ffffff80000003fffe0c000000006071800c1f0f8181f0400c1fcf3c03f01f80ff80f000001f801c01fe7ff300000007f9fffb0000000
  | 0, 12 => 0xf0e3801e3e1f03c000001e000007e00038f800001f800038f80003c03f01f80ff80f000001f800001e01f800007c007807fe00007f000f0e3801e000003c3e0c01e00001987240130300066030201300403fffffe0000000ffffffe00000019fe37f1bff07fe7fffff1bfffff
  | 0, 13 => 0xffffffffffffffc0fff1fe0ffee87e71f38f9fefc1f800038f80003fc3fe1ff8fffcff0f831ff8fe78001c000007c0000000000000000f00fc07e03fe73c000007e000007ff81b3ffe0ec5ffe0053ffe00883fc0fe07f007f0ffff3e07fe37fffe000fff83807fff380ffff080
  | 0, 14 => 0xf00fc07e03fe73c03ff07e03fee07871c00f1f0001e1f0600f1fc03fc3fe1ff8fffcc0000c03001cb9fe1ff0ffc7ffe7f87ff8ffc7ffcf03fc18e0fe277c0c6318e0c7aeffffffc0f1f0f9ffe00000f00003c03f01f80ff80f00e701f80e101fffffffffffff87f801f03f803f
  | 0, 15 => 0xcc03671901d8833000a019001107ff1fc0fff0fe1fff07c0fffcfc3c00e0078007c0f000300780079ffffff1818040fffffff1818041fff181ffff8277ffc031fffc72effffffffffffffffe018fffe3977fffffffffffff0f0003007800799fe37f1bff07fe7f807f1bf8e7f
  | 1, 0 => 0xffffffffffffffccc6358e6c7ae98072039003e00601fe03901c603f3c7dffe707e3fcfe7effe7e1c601800ce0203810060384e020082ff30007fec0003fcc0007fec00000000000000000001fffc001ffffffffffffffffff0018c03801e81ffffffe3203b17ff8000e320000
  | 1, 1 => 0xcc00071901c003339c071938407ff8003ffe0001ffffe73fffc6883c38e1c78ff7c0f0ff31c78ff79fe7ff3ffdfffeff9fffbffdfffd00000000000000ff3fce73f38d17e67fb3fc9ffc5f99ffd3fc9ff88000001c000700000e701c00e101fffffffffffff8180c0800c0f1c
  | 1, 2 => 0xfff00001e00003ffc00001e00007fffffff01ff01ffe0003f000000003ffe000ffff000fffe000fffe000000e3e7fbf0000000e3e7fbef03fc18003e073c0fff18003f8e18602339080e046180e1390802083c38e007800600f0f830078e0401fe07f03f803187f801f03f8023
  | 1, 3 => 0xf00fc07e03fe03c006300e007a07ffffffffffffe66030201300400000001f83ff9d0000001f83ffbb807f03f81ffcee01ffe3f81ffddffffff82606003ffffff82600801987240130300066030201300400ff39f9cfc1f623fc0001cfc0001801f00f807fc06007fe0f807fc0
  | 1, 4 => 0xfc18003fe74003ff18003feeffffffffffffff9fe01fc6fe39ffc0ff06303f89df03ffc6303feba19806ce0003800667394e00708000000000000000003fce00038d17fffffc0f030c1ffffffc0f1c4803c3800078f81c0f0f800078fe381f807c03e003107e001c03e0022
  | 1, 5 => 0xfffffffffffffc0cc005806c00efffffffffffffe1f800700f800883fc0fffff07ff0ff003ffff01fffffffffc07fc07fffffffc07fc0f031c18e0c0207c0c0318e0c020fffffffffffffe000000000000003338d9c64ff620ccff29c64ff45fffffffffffffe0000601800e40
  | 1, 6 => 0xe3e0003fdf8003fce0003fdf7fffffc607c13bffffffc6063977ffff060000000fffffc60000001e1e38ffc383c1f8783e7fc380c3ffffffffffffffffc00ffffc01ffff8003ffe0f07ffe0003ffe030ffffffe078f87cffffffe078fe781e1c7003000300787c180307020
  | 1, 7 => 0xfce3e71f3fdf8000000000070e7807e03f01f001e01ff83f01fc03c0ff07f83ff9df03ffc7f83ffbbe07f83fc1ffc0f81ffe3fc1ffc1f00fc07e03fe0000000000007007ffffffffffffe01e001c00e000f33c6dff67e7ffccf0001f670001ffffffffffffffff8000fff8e1c
  | 1, 8 => 0xfff03e7ffc018bffc00e7ffc0117ffffffffffffe1e000000f03873ffffffffffffff0000c1f801c81ffffff0038001fffffff00380030fc03e71f01d883f39ce71f385107e01f00f800fc1f800700f800fbc03f01c00ff00f00ffc1c00ff01ffffffffffffffff8000fff8000
  | 1, 9 => 0xffffff80000003c0fff1800000000000000000000001ff80001ff03c0c707f830781f0307c7f830183ffffff03e00317ffffff03e0022ffffff8e0c0207ffffff8e0c020ffffffffffffffffe0183ffe390300c606303e09dc03fffe303ffffffe3fffff83fffff83fffff80ff
  | 1, 10 => 0xffffffffffffff00c0318c0c020fffffffffe0001fffffffffe0003f33fd9fe4ffe2fcc0001fe40001ffff80fffffc07ff8060fff8e40fffffffffffffc000000000070e0000003ff1fff80000003ff1fff3c3c71e0000000f0f07ce00000001e1c700007c0e0787c180007f1c
  | 1, 11 => 0xfff1c1fffc0207ffc031fffc02087e71f00f9f0fc1f9f0700f9fcfbc00601f80e780f00e7c1f80fd80001ff00007ffe0007ff80007ffc000fff8003e1f0003fff8003f9e781fe0ff07ff3be07ff83f07ff03fffffe0780060ffffffe078e041fffffffffffff800000003f803f
  | 1, 12 => 0xc031818c0c020700c0318c0c02087f81ff8fe0efe1ffce7f8ffc2fc3300d806400620cc00280640045fffffffffffffffff394ffff0a2fffffff1901d8b00c03180000007ffffffffffffe000007c00000fff3ffdffe7fffffcfffeffe7ffffffe06cfff83b160180001818000
  | 1, 13 => 0xf0f1c7fe1c1e0fc3c1f3fe1c061ffffffc0f1f0f9806018c0003873fffffff80ff80ffffffff8000001fe07f03ff03f87f801f03f8e3ff00fc07e03fe03c03ff07e03fe07f87fc3ff1fff9fe00003ff00003fffffff80ff80c0300c63001c81e1e38ffc3f3cff8783e7fc38edf
  | 1, 14 => 0xf00fc07e03fe03c03ffffe03ffff807e03f01ff01e01f003f01fc0000000000000003ffff3fcffe37ffffffffffffff8000000fc380c3fffffffffffffc0000000e6c7aefff8c0fffe0103ffe018fffe0107c03801f80ff00f00ff01f80ff001e006003c703e078701003c7e3c
  | 1, 15 => 0xff03f81fc01fc3fc00001fc0007fffffffffffff99fcfdfecffbfc3fc0fe07f007f0ff003e07f007ffffffffffffff8018003001801dfff007fffc000fffc003fffc00187871c00f1f0f8001f000001fc703fc0fe078007c0ff003e078007806601300d800e819800b00d801d
  | 2, 0 => 0x7ffffffc0000007fffffffff8003f060001ffe0003f060003fffffe0640062ffffffe0640045fffffffffffff86600140320022fffffff1901d8bfffffff1938517807e03f01ff01e01ff83f000003fffffffffffffffff831ffffe78000000fcfffcf8000000fcf8fdf
  | 2, 1 => 0xf001c07e001e03c001f07e000607ffffffffffffffffffffffe0003f33fd9fe4ffe2c0000c03001c81e01f93fc07fcef807febfc07fddffffffffffffff3cfe3d8deffbe87871c00f1f0f800000000003873ffff01fffff80c0300c03031c8001e00f003800180780070038003
  | 2, 2 => 0xff03601fc01883fc00a01fc01107e71f00f9f0fc1f9f0700f9fcfbc03f01f800700f00ffc1f80e1001f9c7ce3e0fb107e7f9ce3e71a2fcfff780000003f3fffb80000007fffffffffffff806018c6063977ffc0d9fff0062fff0029fff0045e1ff8ffc3ffc1f87ffe7fc3ffc3
  | 2, 3 => 0xf000007e000003c000007e0000007ffffc0fff1fe1fe31fc0fe3dffffffffffffffff0300c6383008200000000000001807f80e4071800ff03f81fc01fcffffcff3ff8df8000003ecfcffe0000003ecffbffc03f00300f880f00ffc0300fe81e063831c1f04ef8180631c18e5d
  | 2, 4 => 0x3001800c007400c001800c00ef807e03f0fff07e01ff83f0fff0fc0ff07f83ff81f03ffc7f83ff83807f03181fc4ee01fc63181ff5df03181fe0f9e77c0f9f1fe0ff6efffffffffffffe00031ac0003d77ffc7fe3ff00fffff00fe3ff00fe1fe07f03f803f87f801f03f803f
  | 2, 5 => 0xccc1b67d939f8b3339fa7d93f7107871c0001c0381e1f0600003873ffc601fffe080fff00c1fff1c8000000000000007ffffffffff1e30cc03671901d883339ca00000007ffffffffffffffffff83fffff0333c6dff67e7ffccf00c7f671cba19806ce3203b10007380e007080
  | 2, 6 => 0xfffffffe1c1e0ffffffffe1c061ffff1c3ffff0f9ffff063ffffcf0000001cfc1f620000001cfce344000000fc383c18000000fc380c3fffff67fffff8bfffffa7fffff17ffffffecfcffffffffffecffbffff3ff9ffcfffeffcfff9ffcfffc180060030703e06070100307e3c
  | 2, 7 => 0xc0e300183e180303e080183f900000e3c0000f060000f9c000030ffffffffffffffffffffe3031cba19806ce3203b10667394e3270a2ffffc1fffffe77fffff1fffffee8000000737f13a00000007363d7730c6c6363e0fdcc3e0e6363fcfbfffc00ffffc007fffc00fffff00
  | 2, 8 => 0xf00e007e03e003c03e007e03f8067ffdffeffffff9ffffffefffffff03fc1fe0ffe0fc0ffe1fe0ffc00000000007fff80000000007fffffffff8c038203ffffff8c0072007870000f1f0001e1f0000f1fc03fffffffe4ffe2ffffffffe4ffc5ffffffffc7ffe7ffffffffc7ffc
  | 2, 9 => 0xfffe3e7ffffdfbffffce7ffffdf07800000f1c0381e000000f03873ffff01fffff80fffffc1fffff8000007f000003f800001f000003ffff03ffffc01ffffc00ffffc01fe000c03e01cf01801cf83e01fb03fffffffff0762ffffffffffe145ffffffffff04effffffffff8e5d
  | 2, 10 => 0xe7e00007d88003fce00038d16018c0fe07cf3b807cf8fe07fb77fffee7ffff8fdffff8f7ffffefbffffffe0003807ffffffe007080f001807e038203c000307e007207fffffff07ff3bffffffff07ff77fffffe37bf8fdffffffe37bfefbe01f8018070407807fe01800e40
  | 2, 11 => 0xf0e380003e0003c3e0c0003f807807e038000e01e01ff83801c2003c38e007818600f0f830078e241fffffffffffc07fffffffffffc0ffffff81fc01ffffffff81fc01fe018c0c607c13b806018c6063977fffffe000f800ffffffe000fe0000000003f803f800000003f803f
  | 2, 12 => 0xcf0fb80de3e3f33c3e3c0de3fbe7ff8dbffffcffffffcfdfffffbfc3300d9c64e77e0cce729c64fd7c061c1000c7c0e0180c0800c0f1cfff0007fff8073ffc0007ffc70e7807e00701f101e0031807003d03ffffe1ffffffcffffff1ffffff9801f001807c406007c601807f40
  | 2, 13 => 0xffffffffffe1f3fffffffffff9e7fffffc001c039ffffffc0003873c03f01f800000f00ffc1f800001ffffffe3e7fbf7ffffffe3e7fbe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 364 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 364 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 364 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 364 then wireAt i else 0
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
  | 5 => 2
  | 6 => 104
  | 7 => 677
  | 8 => 591
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xbe877cf976ca45f2
  | 6, 0 => 0x8618e82286000eb785a70751837487df832eb2778124f8f180a926b57c90f78a7b5a375c7a54447a7a13a74277c4b7497782e83a75ef5698757b5ad2747154096f95699b6d765ca86cfe66d46a479d8a6a2d0a94686c71a9683bf6f66550da5d64166a3061e85d6b61bcc1eb60b5e79b592b1e2c5817eda155e56e2f55be49a755af3a855515c153547df3b753d2b87253b470da52eced674c93b3e14b18724c4909ea5c4643d08e41c4eca24141a5173828890631d63b202f8e06bd2e9beb312c81572b29853a5523d79c0f2193b55f187c914c145eaf6513215920115098950ff645c50c977ee2096e658e0927a9460635437e0447217001feed0d010cd181
  | 6, 1 => 0xfbba0956fa107b68fa02fb97f53b0bb6f42fbe42f1d47c7bf0a3ce44f0508ee1eeb4e6d4eae2264ae5923f70e3ad8c23ddc98b67ddadd18bdca3fa1ccee396a9cc73e1e7cb784446c8a6e806c6154cd7c125cd24b918bb1cb78149eeb6cee82fb239ecbcb01dfa67aed3e04aae4aeef6ac60532aaa96098aa21cc1b0a18d2ee7a0fd69d69f6bc9ac9d402be49a6ecfa495fb8b598f04d4768acf2a4389bd4ca9
  | 7, 0 => 0x1974aa8019352012192d469019011df9190017cc18de981818b4b6de18a9740017588bd21720c0661699bfe7160015d615fdd88f15aefde41592916214afd45f14872f9213a9910b12d2d9e1127e36851268587c1212276e120d0f3e11b81b06114e9fe2110b8b27101efc050ff450c10f8bd8ba0f65be950e4e98e50cf653c10ce1019a0c51f0e90bea918b0b7efc6a0b5aefaf0a3489ee0a035224098bc15f091d34640901d23908f1810d07ef270a07a686a90796f16d06e6829306c1b9a90657949e060a6a3f05d6688d05b2248e05af99e505adbcb60587632c03ab2eb503075332023408b501c0a2e700f8bb3f00ef0bbb00ddacaa002fca7e00241436
  | 7, 1 => 0x2e50538c2ddb2bc12d0125432cfff2c22cef1b112cb9b1a42ba4fcdf2ba14e5f2b8c9e672b30777a2a9d141729a875a9298a8c992983746e297ddec929610f8d2920ff972920c36128a985ec2890f660286b66a52866c5e22836015e282cd63b2809075c27e3a36327da2af827af2f06276891f826bde4b626a07b012672f77f26284f6825b8ea7e258bd4d2254713a624a1ae6b247b94462460eddc23daaaca232dfb7622ee67972192358f213bbbe820a3afea206a95232022f7f52014f6c61fc5d5bb1fa05fb21f6805141f3b29621ecc99401ebb6f221dd253aa1c6f07e31c3b05ca1bf5e1041b5428471b15c9c41ad6f8951a8dc5bd1a8af6b41a8570f7
  | 7, 2 => 0x4935cbf248d1af4748a6f85548471d16483e998a477ff63c4772ad2b473d2f164731c8724643d08e45569c91448f6a41438f2f864361a93f4349625442aa1d8c428bfec1420d370441e127b14100951840f555e2409f4b5c40968894406ff8b63f761e8b3f710af23df16ff83dda4dfa3dab0aa53da1925e3d6d90453c7aba583c26095c3a5d83a83a44f8b739bcb5ef395ef974395d73d238da17eb3812d84c37e3cd17373c43c536fe534f36dc3d4e35b85606356cfdb334b36ef2347febe23468a50d344a79b0342ef2dd341521d833a2557d33496db632d18c0132cf99173299656d32836293313a738430be6335309b9252305d900f2fa1bc442f0fa6db
  | 7, 3 => 0x64b2fce3643dc7a963e0daa363bac07e638a34b96333ab20632d2c4361c56d4a61bb2db46145a55360c1d61d6075211c605eb2c7601628c45f7298b15e1180a65e0f23d95e0928005e0501665c739df85c1c1bfd5bc0aead5b6f40065acaf7bb5aa9b1995a63e9df5a25d2055a206e6359ff99ab59c7dc1a59c2f26f58d6503158a93bd85807afe658010b3456f7d37c55fa805555e8acb955e5f96d55db901b5554c4da54907275547ddd8e5465500e5433337c531b31dc52ffcd5b52052695515b7ef15046531d5022e8ca4eee4c044ebea1d94e1cfbd54e0563884d2508124ce4c0ac4ccbfc314cafc42b4c3883bc4c30b8a94b8939094b302ba04a21be96
  | 7, 4 => 0x7c55f4947c19601d7c0430ef7bf345f87b4e07a079fe4d5179fd4f837950d6077907a32f78d1c25a78273e627821608f781e80ad77a1ec977787a4287746b30e76c4e5a27699c30f76517f1f76448d11760a71ff753ab31974d1db6474b710647477b3817442312e73f4cb46736600f47318b3507304484972e5b64171b92bee70988420708c04e07086a13e7029254a6eedb2f56ec382776ec311bf6e9d68526e295eb96e1219f96d42a04f6d3e6cc06ca771dd6c49f5e96b32bbf06acb82e9695fc0e76955feca68b4945967dc0ae867d3e13b677801c767764c096748d2f266ec538866cc67206630f78165cc2a05655d8d8c6524d4b464e7d4c564db244e
  | 7, 5 => 0x943cb66993b6f3a1936339c59288cbd191c34b28913362cd9119dd4e90faa97290e37b6190d264e29058e3418ff38e718fef2ab18f37f5358f156fc48de348168b9e866e8b68f8838b58c5d48b3519de8b2028188abfe65b89ce6f0d89a4f14a8952466988c23656883672208822531b87370800872bd33786e6d8c386aa7b2e86824475867edc2c8627a0008593ee4785325e868528e16b848f9194846045eb8415ca21840328a083e9d2f58376031f835861ad8323c83582b12802828ebdde823cb99581da1edc80ef5cd980b06233805cd3f8802d20f97ff077797fe6e5eb7f7740317f2dd79a7e48a8c87ddf8e827ddc7ee47d86dfe77d6d98b07cfd474b
  | 7, 6 => 0xac013418ab407601ab1a4f76aafa63baaab83339aaa356f2aa9ffc77aa313ca1a9c261e0a97aad3aa8e14650a8b1febda890d603a8564541a743bb96a73b2015a71bd314a668c145a659c14ca6469128a610798ba5b70c88a58557aca55bcf25a4fd14e4a454e127a428dcbfa34b63daa27a91eba1dbaa9ea1a089eca19e9133a11191f4a0eb77cfa0d8e4b1a098d4169fc0af1e9f9ed0dc9f3969fe9f2be9f79ecd34f39ec5eda99e7f10539e0ff80c9deffbfd9dea985b9d65f69e9c8dd2db9c542b6c9bf03e8799a96ef698aea37a988b170a982f7a069805368397e4484897acbdb197332a1496f8b9d8965daa89961813fc9602e4ce95100f3094b41c9b
  | 7, 7 => 0xc2c1de76c2b9eebec2931cfdc27e8ab3c27c6a58c25a6ca3c19b1954c1609695c10650aac0e0b92ac0d4ca20c07bc497c047c27ebfde1f47bfba1f23bf4dab3abf2e94b3befd5c2bbd816734bd55688bbcf6278bbcdfc417bc9bec52bc2d3522bb9f4ed8bab069ccba97fc73ba6f598fb9ff00ceb934e840b8deae60b89a4bd5b82b01b3b7f93498b7df36a2b7ae08a2b777c4cfb73af671b710088cb7032904b69d1d95b6818d58b60d5220b5c738d6b4e29900b45d2689b458c049b41c3e82b3f2876fb3dc40a1b398956eb39446b6b2df2d80b2de4f3db1f388b1b0bf3f19afe18784afb30629aee6cad0aea20834adfc068cadc0bf04ad59dc9bac9d4b7e
  | 7, 8 => 0xd538babdd44340ccd43ee6d4d409b719d4098521d3e910a0d3bdb869d39d0fdcd3621b8bd317b4a8d2b6aafed26a4b41d225369ed1d2126fd130158dd0e5aa67d02833bad017bc1cd00e1af0cf0cfdf0cf007eb0cef0f6faceb9b6ddce357ed4ce143b7dcdd86f38cdb77154cd886acdcd679067cd1745c4cc0e2a03cbbbebbacb9f11bccb48cbdbcb214f4fcabe6fb9ca351ed0c9f6ecd5c9f1c9f8c9a1d99ec99fd735c9698730c952a32ec951df9bc94815a8c945605bc926dd4dc90f67b6c861f688c80901c9c7699c7ac72e71cbc6884f55c653f241c639282cc6348c06c56630fac560cd58c5035164c45af3f8c3bdd840c3a4fed5c37f223bc3632fc6
  | 7, 9 => 0xf2967310f1ceadc0f1beeb15f19545e5f167fef5f148da4df0efa983f0804fb8f00b8408efe4621aeec48db2ee8ec002ee8b52e2ee587d50edb1d2a7eda552d0ed555438ecdcc4eaecb0f16cec78d068ebba789aea57d1d5e9d2a346e9cd3fa4e9b89e12e96fc3b0e90618cae83af9a8e8058559e7dad2e7e74bdd42e73c13c8e560b635e52a800ee4dbbbece48d0c5be485ba91e4751f24e412214fe36cade1e15f62c7e07c1b2be02ea024dfc9c29bdea2a43dde6b731ade2370f6dda7b50cdcc2863adca3a57fdc9f5b07db47a8dbdae8fa02dae51c02dabdd3b8dabbe70ed969bdaed8c02ba6d74b9fccd70669b1d66d3753d664b981d60f97a1d5669d3b
  | 7, 10 => 0xfff47b90ff8b23f4ff369139ff15231afefe296bfeda6fcbfe8e9f94fe4105c2fe3e28e3fdf82894fcff1238fc6475cdfc5978d2fbf45abefbabf493fb91e5e7fb78329afb33ed66fa61d661f9fe96e8f8d8e4d7f8d00629f8acc2f8f89666f9f87c35dcf7adaf7bf737edbcf7231d4af6a95778f65bf670f50fedf3f494a606f477ebd1f3d57e77f3991c26f329fba9f2eaf353
  | 8, 0 => 0x1f1de2f31cf51ab41cefb7121cd5a4781cca14431c923b1e1c4f9d401bfa5e071aea0a4d1a8a871e19cec22118391aa417beeb92179e92531795e897173498bd168f19c1166637bb15ecdf7b15c9f8f413e901b913d5d671131dc8b912afea60127e08431203cd3d11f56dd8118dea88113f630611337061111e3cd810fb98ac0fccaf800fc3b1df0f0eb80d0e249e6c0e0815b50dd52f760c0d30c80bfe0a830b0609310ab35a530a944c7d0a6e173a09ec4ea909b19a3509362f250833f081074f616d06f173f9069324130630f1ee060b2a7f04dcbd2404d926380480527b0417da74039fa6b50335e21d02aad2c501dbcf0800e490f200e34df10028e6e6
  | 8, 1 => 0x394fb8b438b59803378e462f376d5ad836b8da2f3674907336703f893665029135758c3a357573b8353ad8eb351f28e73517af4534f2412833edf9433396ca93326090e2321af598320ae77e31e4c1ee31cd2cc2311d5e6430f8a7682ecb0af82e8161812e0e189b2dbc729b2d35ae4d2b7e99432b1278c22aef8e702adb030f2a709c152a4594b82a4383fa2a2fc9032a2b821e2a134ad929d9da5e29c14690299e18fb298a64c92946da2728e43b1e28c93b4a281f543527b71d74277001772740100c2629e4ba2617efd525050bbd24ebbc02248a766324159b892406283b23c8f7f12337f35b232dfb76224ab55920e76f1520e0c95520d44a1520b83af5
  | 8, 2 => 0x5288adbf5259d3f651e8ca4850a5f51e4fd860234fb656414f0792e54efaa39d4ef8d9b44ec5b8574e3841324e0b92d54d1f0d0a4c976bcf4c8095824c75e6344beff0934b8bd0864b7de2204b68370a4a65c9ba4a46c8134999d4f8493fdda948f6e8af48c49ed048b87995488128734824c61847aeab8247aa8650479eb2bf4729fcca46e797ba46710d20460f732745ec0c414518904744a1f9124464ac9d43f310de43007ac442cb515e428905764273a13c426ce242423f6bc241a5e61041a4c5f74127055141063c8740c7e707404bf1993ff68f7c3f3c68383f20088e3e8e344a3e70b6583dcde5873d421e443cecc7523ba10b093ab903833991ba14
  | 8, 3 => 0x6d7021b16c2af9786be59fe46b6945db69dfb63469a020e96990f250698745fb6905f1de68cac957685e33e16731f4e2670c27f9669636966673a3f36633c4bb661c891c65c41156650d018564fe0ced63e0daa3634f8431632cf8986256236e623d59bb60f9e0095fc487ff5faa0f485f78e8c65f26e47d5e9e16115e76f40d5e48a0085e10b92b5d220a4f5d17cb925ccd19515b61707b5b104e755a3189ca5a2a1e4759c2f26f58d9d41758afec95586e33b0586cdc5d5783654a5709eed657071c3856cab36256bc14ea5648323b562090c7560e573b55ca6f1f55c29590557aa3be54faa4b653a138d5538ddbd7536d36bc53064a7252f4ce4052c2d720
  | 8, 4 => 0x863dcb3485618e778552cf17848e7339847d64f583f51b858379858d82de9adb82912c53826e746481825f1680f8674380bf2f29805cdfa17f4e6f717f3218677eb1fcf27e439ce07df89e587dbe67387d7af2fe7c5139427bf5a68f7ba151157b6994847b4f81ea7b0410d47a8304277a7d51517a73dcc57a0189a879eed83c78e1d93d77b1e1af775fe21d76f5200b769239d87656ba3b7610422375e51f9075ae762f75a338447588bd35758352767546e97a748f851c7487d28873f5bfea73c806ee72533f0b723112c270c409cc70a561d7709f29e0709007b36ffb47d66ffad12e6ff842d26fdeeb236efb5b9c6ecbe70b6ea32dac6dc9ac696db13d6a
  | 8, 5 => 0xa0953c5ea0580e3aa01ea3699fa8003b9f7083209ea809f79e7fde839e2ebeaa9e2240289d99e6009d88b8ae9d7dd3be9d5b548d9d058f449c702a6a9c2c93259b8568679af4a6149ad418ce9a1ae87b99f35381980b9786971576b396d0746a95cf9faa95a5e40295152c9b94701f16941f9bb89403e07a93ef512a93ed392e93b4f3169380803992e93b1e92b76c1d924c0e4492271bc392251e7691fccd4b90cc62828fba1a8b8ed83cbc8e6174548dbb17a38da96a018d7050208ca08ee28c564a1f8bfe1f158bf9ac1f8b74b0488b313f378a80765f89cdffe4898adeb0890870db878f7c00878bfb77873abcfc86ca8c4986c9be1286ac8cc8869920c3
  | 8, 6 => 0xc01b633abf932072beaa9bedbe9151c1be7b3d42be309d07bdd5bfcebd29a123bceb6dddbc61b383bbe65413baf6b536b94a71c2b94a176eb8d96746b8c5c946b87c35b6b7f3667ab7730209b7304f88b6e81122b6c6f64cb5416367b3a73663b36f1e86b34f9867b2eae545b2dfa337b2c58594b1c03c6db0ede802aff52370af547629adb40031ad3efc7bad2b887fac905a35ac857047abf439c8aba72f48ab623f55aaaa1b96aa5b6ceaa9950cc8a9167427a8d2b317a7b45779a7a34756a787170ba77df1eca7451c10a7325707a6c36e48a69ea38aa68a021da6132c8fa5979a20a53320f5a391f60ba390573ea3743940a22ad984a1f93924a1893cd7
  | 8, 7 => 0xdb78bcafda3bba91d9690896d967bda6d8bf007fd8a178c2d87e4693d87c10cfd85ec19bd7eb251fd76b586dd7575791d70629ebd6a54b75d64c01abd56e1b5dd4950c5cd4029aa7d3803890d170931fd12c9509d0512d86cfb04a49cf539ec1cf2bfc21cee4c0d7ce24560ecdfdc547cd75390ecd087d4bcce884b5cbd11ae8cb56f0a8cb4cccc0cb2b9d74cb166e46caea6e3dcad798a1caa8a944c93813c2c8f62405c8589d31c8056c20c78ef939c74fc98cc749d4ecc647bb61c5abd254c4fea445c4c8dfafc4c3a943c397ce49c28895cfc2838668c25a6ca3c24a4dcbc23db30dc1c961a3c1c7c6d9c1a17268c1809138c15f4a0cc1162fb5c036677e
  | 8, 8 => 0xf8213c27f7e6f7f4f6b1a46cf69e198df65a6128f6177178f605fcfef5d284e5f59ee1c6f589f083f4ea3e47f4d53b27f4062968f3f7ad9df3b5d1abf3481209f308b9fff2d2750bf2721ab8f19e7e90f1585dc2f11ca230f110d2ecf09436cef08bbb4af023cf4befced22eefbe63c0ef56e089ef463ff4ee936416ed4cb68ced407379ec49cb77eb937f53ea8d9840ea52f08fe9b0e5b2e8d4bc73e8b01f58e7b46f4be7919837e7484ecae682d354e548998ee5439b84e54102c5e3fb291be3e7eb29e3db6be9e145aa89e052c65fe04b7191dffc3c88dff6d8e6df995cf2df632782def13f23dda70b2cdd836026dd2676c2dd19f566db9cc1d4db78ca7c
  | 8, 9 => 0xff1600c5fea82cddfe1aa226fdae81a5fd144166fcfd74c7fc967103fc8ff33efc8bfe9efbd7cab9fbb7c077fb7f6cb6fad91c3efa3b72c5f9cf5244
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47dec9a6b6d54d50f2d292fa8ecd3d5fe9c2f82f95aa83b7faaa179779a31aba40904481bd7c19601d7b9511f56ec382776992b6f763e0daa3475dbbe83f2081f131caa44b2efa4227227957f719d9378513753dcd12859ef00ebf39420a79ceff0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x388c0a98600001214c200
  | 6, 0 => 0x302a61000000000000c00c22184020016015200000000000062158304c040042a9840184620c130100014829008010843080400c202a40400460c1201000b00a9010015830480000c202a400000694c2000012046101470d9200c06300318260200414c1201003180a9000014c01880000092984011c30402301000000000181918304c0400c0a98400003601520000308609000015830480000c202a400000694c200
  | 6, 1 => 0x3086090061118304c0400c602a4000053002200ac230609808018c454808004c22a40518028c1301c223060980e1188304c04000000000788460c1301c42b06098080184304800008c1824020063115202003188a9010001641480708c4182602004150c201ac310609808000653080000c41824040a460c13010000ca6100470c1310c04002c182400006101520000000000018018c05480000a600440184620c1301
  | 6, 2 => 0x298051000000000000c000929840000431052010020a011008018c45480800c422a404001601520000302a610061188304c0710ac182602000000000300298051000000000000c006c02a4000063015200c2230609808018c41480400c2182400003254c200003106090161118304c04000000000600260c12028c02c609808014c204803088c18260358460c13010000ca610046188304c04000000000216460c1301
  | 6, 3 => 0xc22306098080918304c0400c0a9840000531092000001c821008000000000c00000000060041406201
  | 7, 0 => 0x1c011008000a01880400c622a404003608520100000000008000000000c000018220000000000030031060900800060088040000080202000081220100000000008000000000c000721a4020063101201000000000200000000010006c004402000000000100182091008000000000c000000000200000c41000000c869008000a008804000001c20000068c12010018a091008000000001000c622a4040000002101
  | 7, 1 => 0xa881000000284000000218202000000a1000030a609008000000000c000029820000008c9201003086090080000000008000102440200000151000030860900800c10088040000000008003054d201002b0609008000000000c000000000600000000010031060900800060388040007024402002148420100000000018000000000c00000000020000000004000000000080000000010000d18240200314c4201
  | 7, 2 => 0xa88100000320408000000000800000151000000000000800d9200804000b182402000281220100000840808000002840800000982000056440201003086090080158324804000520a40200320c9201000000000180016314804000301c40200460c920100000000008000000000000ac1824020000015100000000a88000000048408000000000800058c1201001b0011008001903880400000000020000105101
  | 7, 3 => 0x190649008000000000c0000000006000381220100182011008000000000800608824020000000003003004290080006324804000001c20400620c12010000000002000000584000000000000005648420100000a6080000060488040000024204000000000300000a20800000000000c0003182402003600220100318a490080019038804002c81c4020000000004000000000200000018408000b00440200620c1202
  | 7, 4 => 0x14a690080188304808006080440200310022010023060900800000484080000000008000000000300308609008000013040000c41824020000015102000b00a90000000000000000002a2000000002100001b001100800c143480400000000040000000003000000508100159210804000000000800000021000000000000001191008040000298200000580e20100318a490080000000004000011820400038c9201
  | 7, 5 => 0x7080000c1300804000000000200058122010000000000000d910080400000000020010440201000000000080000530400000000c2000005905201000000a88000149008804000000000200460c12010002c0510080000230408000929a4020000006100000000000080159210804006c88040200000000000000c609008000000000000c6292402002048020100000000010000004840000000242000000000004
  | 7, 6 => 0x1800d80088040000182204000004c10000000a208000149018804000002420000610c12000000000000000000000000000000008000280220100000a60800000a10480400000000000000000000000008a88100000000010006201c402000000610100004429008000000001000c622a4040000000004000000000180006304804000000c200000000000100000000010000000000800409004020000000004
  | 7, 7 => 0x20000000000c0000000002000000000400000000020000000000c00629884020000000001000140110080006214804000001c2020000000002000000108000000000004000d1824020000945201000008a88100000000008000700440200304c920100000000008000a434804000000000800000000020000000001800c10488040003004402000081220100000000020014903880400000042020010412201
  | 7, 8 => 0xca290080006038804000901c40200038022010010a4210080000000004000022a2040036480201000000108000000000008000000000600000000030000c09100800060088040000000008000280e201000000000000000000010006c10a402000000000300000808808000000000c0001024402006311520200014031008018c54480400000000020000000004001b0011008000e21480400000042000000000001
  | 7, 9 => 0x400000000080036480201000000708000000410404000302440200360022010003207100800160088040000000006000280e201000000000180000054408000b08240200000000020000007080000003044000000180202000008c102001b04290080184304800000000000800000151000001ca29008000a01880400ac10a40200000c410000000050800000000000c000000c200001640a201
  | 7, 10 => 0x232609008000000000c000b0044020000000001000000908100058054808000001c200000000000400000000010000000000400051924020000000001000000000080041100804000002a204000014c100003188a9010000a04880400051824020000006100000000000200016434804000000000600460c12010000005081000c531080400c620a40200000000040001c09100800c131080400000000080000000001
  | 7, 11 => 0x132201008000000000400c41824020030485201002b242100800000000000000182202000000a10200320a4900800003044000000000008003140220100000000000001603880400c629240200000021010031882900800c1008804000b00c4020000000000000000000200000000008000000000800048c9201002b02090080180214804000022a20400620c1201003188290080149304804004c8804020030412201
  | 7, 12 => 0x1c01100800000000100000000006000000000100310609008000000000c00000000080036015200002b060900800000000040000298200000000a1000000c60900800c10488040000000004000580e2010010240100800000184040000000002000580620100000000018000a3048040000000002000010c10100000000020000000000000c218240200610c120100300429008000000001000000000060030402201
  | 7, 13 => 0x1800c1048804006081c40200000021020018809100801883048040000000004000000000300000a608000006008804000001c20200000c1100000000000200016324804000000000600018c1201000000000080000000000006281c4020005812201000000000100041100804000518240200058c1201000146210080000028400000018220000360022010000c62900800c1514804000000000800610c1201
  | 7, 14 => 0x3188a90100188304804000000000800000021020001c0910080000000010000000000200000000010000000002000d800880400ac18240200000000030020a0110080149048804000001c20200000c1102000000000200000000008000302440200000c11000001401100800000084080000182200000014c1000000000001800000384040000000002005240a2010030860900800000084000007004402000000e100
  | 7, 15 => 0x2b22010080000000004000000000400000000040000009080000000384040064192402000000e10200000030808000000000c0000000008000000610000000030800000000000c0042824402000014c100000000000000000000004000000c2040000000004000000000180118304804000b1824020000000000000000000200000000010000022a20400000c11020010a051008000000001000c21824020000812201
  | 7, 16 => 0x5080001050388040003024402000081220100000000008000000000c000b18240200564c120100000a6080000163108040000014204000294520100000000008000a0388040000000008000001210100000010810018c524804008280c4020036085201003188290080000000004000000420000610c120100014031008000a0488040005004402000000e100000006088000118304804000000000400560c1201
  | 7, 17 => 0x1b042900800000000040000000002000000000100232201008000000000400629824020000000000000000a880000c13008040005024402000014c10000000000000000000000c0000000002000094d201000000508000159100804000000000600049452010001c09100800c832480400000000080000000001000000708100184304804000000000800000000010010a42100800d920080400002982000000000003
  | 7, 18 => 0x1322010080000320408000d1824020000000002000000708100000530400000b014402000194d2010023220100800d8008804000000c2040063109201000000000200016214804000000000800314c4201003188290080000054400000001c200000000000100000030810011830480400608044020000144100000000508000000018400000b004402000000000200000000020000005440000000000080000000001
  | 7, 19 => 0x460810000000000c000018220000000000030002c05100800000000000000000008000090d20100000090800000000000400001822040000000000000000000200000038408000b01c4020000000003000000000200000530400000000000200000c1100001b205100800c1300804000b00c4020005812201000346090080016008804006c88040200460c1201000000000200041008804000729a4020060085201
  | 7, 20 => 0x20018c454808002081c402000000000100312609008000000001000608244020000012100000000908080006008804000029820000000c11020001462900800061048040000000000001600220100000000020010530480400000000060000090102001826010080000000004000b02440200028c1201001b220100800000000100000024200000000000400000640810011821480400000000080000000004
  | 7, 21 => 0x28c120100004071008000001840400000000080000000001
  | 8, 0 => 0x18000000840400000000000000000000000000000100000000004000000000600000161010000000000000000000080000000000000000210100000a4880800000000080000000004000000000300000000018000000001000001082020000000001000000000000000104404000000000600000000040000000002000000000080000000002000000000300000000000000000001000000000080000002100
  | 8, 1 => 0x100000018404000002420200000c910100000010808000000000400000802020000002101000000000100000000004000000000000000000040000009080800000000040000000006000000a1010000007080000000000100000014202000000000100000420808000000000000000000080000006100000000108080000028404000000c202000000000100000608808000000000800000042020000000002
  | 8, 2 => 0x10000004840400000822020000000002000006488080000000000000000000800000121020000000000000000000100000000000000000e10100000000000000000000000000000000000041101000000a88100000038404000010820200000061010000000002000000284040000182200000000a10200000070808000000000c00000000000000006101000000000100000000004000001c20200000c0101
  | 8, 3 => 0x90800000002840400000000000000000004000000108100000000004000002c20200000061010000000002000004344040000000008000010110100000010810000000000800000000080000085101000000708080000008400000018a20200000000000000000002000000000000000000000000014510100000030808000030040400000000080000000004000006088080000304400000022a2040000101101
  | 8, 4 => 0x828808000032040400000000060000081101000000000000000000000000000c2000000000001000006088000000000004000021a20200000000020000001081000000000000000000004000000000200000a68808000000000000000000080000002101000000308000000000008000000000000000c41010000000000800000484040000000008000000e101000000000180000058404000000000200000c8101
  | 8, 5 => 0x5080000000000080000000000000000210100000a4880800000084000000000000000014d10100000a688080000054400000018220200000c5101000000708100000000000000000000800000c4101000000108080000028400000001c204000000000300000000010000032040800000000080000006102000000b080800000000080000282202000000e10000000070808000000000000000042020000006102
  | 8, 6 => 0x6088080000038404000002c20200000c410000000070810000031440400002922020000006101000000000100000008404000001c204000001210100000848808000000840400000000020000002101000000000180000000000000000000200000c110100000000010000050440400000000060000015100000000708080000018408000000000000000c110100000000000000000001000000142020000000001
  | 8, 7 => 0x7080800000084040000000000000000a100000000000180000000000000000c202000000a101000000000100000000000000000000600000811010000007080800005344040000000008000001610100000070800000042440400001082020000000000000000000080000008404000000c202000000e1010000003080000000544000000182202000000210000000000000000045440800000000080000006101
  | 8, 8 => 0x6088100000000004000001c2020000012100000000000180000000004000001c20000000c11000000005080800003044040000182202000000000100000000008000000001000001022020000000003000000508000000304408000000c2000000000000000000108080000018408000000000000000000020000000002000000484000000000004000000210100000000010000005440000000000040000000001
  | 8, 9 => 0x60881000000384040000000008000000210200000000020000000000c000002420200000c1101000000708080000514404000000c2020000000000000000908080000000008000000000400000c01010000003080800002144040000004202000000a10100000000018000000840400000000040000000000000000908080000324404000001420200000c1102000000000100000000000000021a2020000000000
  | 8, 10 => 0x800003044000000000008000000e101000000000100000000004000001c2020000000004000004288080000304404000000c202000000000200000000018000000000000000000040000000002000000000200000000000000000000000000c1101000000000100000000000000002a20400000c91010000000000000005044040000000006000000a10100000000020000054440400000000000000105101
  | 8, 11 => 0xa88000000028408000029a2020000000002000000b0808000000000c00000000020000000002000004288080000310404000000000600000000020000005080000002004040000024202000000000400000608808000003840800001822020000016101000006288080000320404000000c204000000000400000000010000000000c000022a20400000c110100000a888080000524404000021a2020000000002
  | 8, 12 => 0x28408000018020200000000040000005080800003144040000004202000001610100000200808000000000400001002020000000000000000000000000000008000002420400000000000000005080800000000000000000004000014110100000010808000003840400000000000000012102000006208080000054408000002a204000000000300000608800000005840400000142040000105101
  | 8, 13 => 0x6088080000000004000000000800000000020000003080800000544000000080202000000e1010000009080800000384000000014202000000a100000000308080000008404000000000600000021020000000001800004244040000014202000000a10100000848808000000000800000000000000000002000000908100000000004000001420200000c1100000006088080000000010000002a20400000c1101
  | 8, 14 => 0x1840800000802020000000004000000508000000000010000019220200000000010000020880800003044080000024202000000a1020000000001000000484040000000004000008110100000030808000002840400002a22020000000002000000000100000000010000001c202000000a1010000003080800000084040000024200000001210100000000020000000000000000000020000000003
  | 8, 15 => 0x800000284040000024202000000000400000000000000000000000001822020000000000000000000080000018404000001420200000161010000000001000004044040000082202000000000200000000008000030440400000000060000000000000000000000000514404000001c2020000000004000000708100000000008000002a200000001610100000010808000001840400001882020000006101
  | 8, 16 => 0x180000000008000000000600000c1101000000000200000000000000022a204000010510100000010808000002840400000042000000000003000000000080000544404000000c20200001011010000000000800000384040000100202000001610100000010800000001840400000242020000000001000000908000000000010000028a20200000c8101000000908080000454408000002c2020000115102
  | 8, 17 => 0x58404000001c20000000c1101000000000000000000000000020a202000010d1010000000000000000484080000024202000000000400000000020000000840800000000080000000003000000a881000000184000000004200000010510100000000010000000000c00000000080000000000000000000200000000010000001420400000c110100000090800000021440400000000000000012101
  | 8, 18 => 0x28404000002c202000000e101000000708000000304404000028a2020000149101000006088100000000004000002c202000000000000000400808000000000c000000c2020000006100
  | 9, 0 => 0x10000000000800000000000000000001000000000080000000004000000000200000000000000000000800000000000000000000000000000100000000008000000000800000000020000000001000000000080000000008000000000200000000010000000000800000000000000000002000000000100000000000000000000400000000020000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 1 => checkCutEntry dom_63 roots_63 9 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 3 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 4 => checkCutEntry dom_126 roots_126 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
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
private theorem z6_160 : ∀ i, 160 ≤ i → i < 171 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 171 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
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
private theorem z7_704 : ∀ i, 704 ≤ i → i < 709 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 704 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 709 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336))))) (range_split (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416))) (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512)))) (range_split (range_split (range_split z7_528 (range_split z7_544 z7_560)) (range_split z7_576 (range_split z7_592 z7_608))) (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split z7_672 (range_split z7_688 z7_704))))))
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
private theorem z8_432 : ∀ i, 432 ≤ i → i < 444 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 432 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 444 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split z8_336 (range_split z8_352 z8_368)) (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)))))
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

def target (x : Fin 7 → Bool) : Bool := (4439806074951719285744747955162150775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [11, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [9, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_96424__k11_aux

theorem PEqualNP.Outside.V_meta_96424__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439806074951719285744747955162150775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439806074951719285744747955162150775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96424__k11_aux.upper, PEqualNP.Outside.V_meta_96424__k11_aux.lower⟩
