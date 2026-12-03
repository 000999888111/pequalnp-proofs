import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_132775__k11_aux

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

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0x3355335533553355335533553355335533553355335533553355335533553355
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xbb55bb5533553355bb55bb5533553355bb55bb5533553355bb55bb5533553355
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xaff5aff5ff55ff55aff5aff5ff55ff55aff5aff5ff55ff55aff5aff5ff55ff55
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xabf5abf533553355abf5abf533553355abf5abf533553355abf5abf533553355
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfff003ff330033fffff003ff330033fffff003ff330033fffff003ff330033ff
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfff0abf533003355fff0abf533003355fff0abf533003355fff0abf533003355
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(1, 0), (1, 9), (3, 2), (10, 2), (10, 8), (11, 9)]
def r1sG : List Nat := [1, 1, 3, 10, 10, 11]
def r2sG : List Nat := [0, 9, 2, 2, 8, 9]
def mpG : Nat := 0x3f
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x767389af65926f6c56e9824e21e7ded9183c791100f1fb7f
  | 4, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff0ac00505c0cf00a0a303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x19e7933549a70d326883
  | 4, 0, 0 => 0x993
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ffe18f389c3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x37201d3328b3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
  scr dom_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_11 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_11 roots_11 goal_11 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_11 goal_11 := by
    have h0 : isConstB dom_11 goal_11 = false := by decide +kernel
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

end S_11

theorem low_11 : Lower dom_11 roots_11 goal_11 5 := S_11.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(1, 0), (1, 9), (3, 2), (10, 2), (10, 8), (11, 9), (11, 43), (33, 32), (33, 41), (35, 34), (42, 34), (35, 43), (42, 40), (42, 43)]
def r1sG : List Nat := [1, 1, 3, 10, 10, 11, 11, 33, 33, 35, 42, 35, 42, 42]
def r2sG : List Nat := [0, 9, 2, 2, 8, 9, 43, 32, 41, 34, 34, 43, 40, 43]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 3 => 2
  | 4 => 21
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x31a833242fc1fd74
  | 4, 0 => 0xf2bf1c27f23c99dadd604af2d82b0ad1d27c8c12c8dc006dc1688639bc5bab33bbba077aa239009b981ab5e686240bea843dd63a829954cc7f92c8017da013c7575ad51c5655956755749f6c4b5faed707cffc57
  | 5, 0 => 0xf14aad25c34ebbe9c26cf6d0bda03d2abaa424b4b4f5a5f5b1a546b7859934fd54429f0f4f517d914d45e48736835fef126ce0d7
  | 6, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x50500000505f0f00000303a0a00000a0a30300000303f0000000f00c0c00000c0ca0a0000000a00f0000000f
  | 0, 1 => 0xc0f00000c0ff0c00000f0cc0000000c00e0e00000e0e80800000808e0000000e00f0f0000000ff0f00000000
  | 0, 2 => 0xf0f0000050530000000300f0a00000f0aa0000000a00c0800000c0830f0000030f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x620988203
  | 4, 0, 0 => 0x40cb44434a0444c52441480440e25440cb0440de5443ca0430c454439a5440d8b448c454428454488a04408e0430ca44
  | 4, 0, 1 => 0x434b24a8c474a8c45440da7440ce44
  | 5, 0, 0 => 0x898c4550206d2a20622ad408194888189a5540c4522a06229d5031164a8188a0540d822a810311d00811408870c455
  | 6, 0, 0 => 0x40c454
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xd063f832f9c183d1e3e7c2e1cb87
  | 0, 1 => 0xffffe7cd1e3fff2993478fe1ff80
  | 0, 2 => 0xfe60000fffc060f9f0b87
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5a77ff3a5891b3e5cae4ca50068d
  | 0, 1 => 0xbb37f7ea102f6ea102962ff37fc0
  | 0, 2 => 0xff75132e5ca962a1017bf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 22 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 22 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 22 then wireAt i else 0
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
  | 4 => 25
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfe15c82be7534393d74b50a8d5cfd886d0ea6063ba27dbcbabc9c056a9fd69fea8ff6ce3a44eeb3fa25de86f98defc898b9b63d7741e9f8d6e7020ce535507d946f337c54144b9063dbb2e993869959f33f4929c1d320e041866bfd112b841120df9d63f
  | 5, 0 => 0xe9397943de0dcf38bc0e117bb9e75b0ca82f04c78d81998788bebc247b039cff4c77250b3869959f1f1843b41ecaff54
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x81100021000a100841000610000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4604610313442344688
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_11 roots_11 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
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

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 7 := S_43.noCircuit

namespace S_45
def pairsG : List (Nat × Nat) := [(1, 0), (1, 9), (5, 4), (5, 13), (5, 37), (44, 12), (33, 32), (33, 37), (33, 41), (44, 36), (44, 40), (44, 45)]
def r1sG : List Nat := [1, 1, 5, 5, 5, 44, 33, 33, 33, 44, 44, 44]
def r2sG : List Nat := [0, 9, 4, 13, 37, 12, 32, 37, 41, 36, 40, 45]
def mpG : Nat := 0xfff
def pool6G : List Nat := [48568228380672]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 3 => 16
  | 4 => 42
  | 5 => 17
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbb12db42a111dd0c91fbb90490f280f98b512b7f86519e0c82d753a77b31cf6c53b1bc5e34fabf672d2a70151f3a0dda1388e6ce127c74d1100966790f1ab1c7
  | 4, 0 => 0xdee2532fbef0738db619c79db1f91fd6ada8e010aca80718a91e55e0a69388dda4f26265a3289aeaa111dd0c96742cca92f602d890f4249c90d2d7508bd349dd8b512b7f8325b32f81848cb780b37b3d7b31cf6c7a87f5076d6501a26667a5ec65a48c0c5d674b9b5d45a58f5c81ec144ac2bb6c43fba32d410bc3103f13e7fd31eb46ea2b4b11832821af7b24b62c951f3a0dda1b2bb57017fe20a20ea61bad0b9cc88107dd3bd5
  | 5, 0 => 0xb77acba7b229b2e9a8aa46bba69388dd9877aea990d2d7508b512b7f80b37b3d8009a0d86d6501a26be951bd5044673d376cf2bb2b4b11831ab71f56111e74520d5ee7a6
  | 6, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc8000000880330000002200c0c00000000333000003300c00000000002222000022220c0c0000cccc03300000033
  | 0, 1 => 0xc080000000033220000332288000000880323000000000c8c00000880111100001111cc800000cc0330000003300
  | 0, 2 => 0xcc000000000000000003030c0c00000c0c33330000000080800000808030300000303c8c80000888a02000000000
  | 0, 3 => 0xc0c00000808333300000303cccc0000888a2220000000000000000cccf33000003330cccc0000cc0323000003230
  | 0, 4 => 0x303000003000c0800000c08333300003030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x21140c814a320f08c5280320508ce14d320c08c5080320b08c8281324508c808131c508c6142310308c20403
  | 4, 0, 0 => 0x502480420249b46881424657542421514a450860242171424215142421509642050904008081354508045065424508081420509342050924
  | 4, 0, 1 => 0x814a3515280474814245087c24508542450e54d400814235082924788092451508040050803205080450809243881424108142474855c4
  | 4, 0, 2 => 0x50888242050c2450884248081424211142420508d4205081450854a4788542420508a4
  | 5, 0, 0 => 0x508542355421508a5014215291d508542501421509000081423014542011421508050142024914388542551a21509542175425008545091421514255085424d542150925
  | 5, 0, 1 => 0x205085425
  | 6, 0, 0 => 0x5085424
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe20e20e20e20e201df1df1df
  | 0, 1 => 0xe20fff000e20e20e20e20e20
  | 0, 2 => 0xe2001ce3cfe001c1c3fff000
  | 0, 3 => 0xe3cfe3fff1c001fe3cfe0e3c
  | 0, 4 => 0xe20e3cffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x90ad0aa90fba80099a56f2d5
  | 0, 1 => 0x890dba90ab90b9a665dbad2a
  | 0, 2 => 0xd0002cabcfd0898543b9a890
  | 0, 3 => 0xa98fd3fda99002ffbeffabbe
  | 0, 4 => 0xab88b8ffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 35 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 35 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 35 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 35 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_45 == dom_45) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 42 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 42 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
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

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 7 := S_45.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(1, 0), (1, 9), (3, 2), (10, 2), (5, 4), (5, 13), (5, 37), (7, 6), (14, 6), (7, 39), (10, 8), (11, 9), (11, 43), (14, 12), (44, 12), (15, 13), (15, 47), (33, 32), (33, 37), (33, 41), (35, 34), (42, 34), (35, 39), (35, 43), (44, 36), (46, 38), (42, 40), (44, 40), (42, 43), (44, 45), (46, 47)]
def r1sG : List Nat := [1, 1, 3, 10, 5, 5, 5, 7, 14, 7, 10, 11, 11, 14, 44, 15, 15, 33, 33, 33, 35, 42, 35, 35, 44, 46, 42, 44, 42, 44, 46]
def r2sG : List Nat := [0, 9, 2, 2, 4, 13, 37, 6, 6, 39, 8, 9, 43, 12, 12, 13, 47, 32, 37, 41, 34, 34, 39, 43, 36, 38, 40, 40, 43, 45, 47]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [16557350584320]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 5
  | 4 => 130
  | 5 => 1194
  | 6 => 1606
  | 7 => 362
  | 8 => 24
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcb5e3c11bc449f7391cf7770199eab0d00dfde03
  | 4, 0 => 0x7ffe1c7e7ecd67697c1def2c7be1047e7b737db67b6d2fc87a41acb7738524fa6d6f1fec6ad53a236acf7e9e6932a607689217fe684a0ec2632b401d61940310613828685f5e8c225ed2d85c5d2a962059a3d72356c0811e52a06e9f4f91ccf74d4b2d854a26df2b494bc577484166044497051e3e7843853e4638303bb7c1073b96bff339e32b0d39d2ef4637c69bde3340692830da52c13014c45c2d524ce32a9fb67027b7244527630c0c25062dc223abcc7d22a410e420f8f70a20b6ab6f1e73872e1d4152621cfa38401ce7a11d19ef193614d2a93014253f810f9d8a260bd89a6d09f4965f08c4963e08b0b971062b499505bb456304049ae80349c603
  | 4, 1 => 0xfb58b0cff9667584f8d488faf704f67df63a0f9cf5b77f89f227505ff12fca2eeffd126ded7307caed4027aaeb33d04ee9f5069ae88afff8e852fd64e3bdd939e11e37ebe115549bdd8639a2dc64773bdad6c165d925038cd8f98d46d8cd8950d895fd82d6fc63c0d4d43049d1b0ab8cd16f49cbce3d10d4c99d48a8c8298a38c67ec0dec16dcb33c0854bb7c065fff6bca5ae6db20864d2b1928206b162a670b0499a5ead41aec3ac9a8ac5a906c6eca82dd309a80497b0a780eac5a729ff2fa6e2d549a67bcc0ba55ecda0a0bdeed2a09708b29ef4a94f9d3115be9c2f099a9abf91f299aaeae39715a50294662cc593be5ea99281062a8fdc904886f10da8
  | 4, 2 => 0xfc4eb4e9fc0616d2
  | 5, 0 => 0xc4c44010c41307c0c2022520b995d940b87c9930b638f590b4b37880ad136230ab3f89609a75e1e0987ab810951d5d60949eea8092de4df0905854f08c4963e080723c707982f4207944b1d0743498b070b46f706eaf23b06d8334406d3b9b006aeb6db066132bb06452ccc05f7c81905c912e005803126056c3ea4056b85070557e1d10557ab8a054a20c90529ddef048f4c1d0483d834044f7381044c81c004249b93041136ca0392bd17038582d50384ae5a033bbb020308aefd02f9021c02f267a4027d7f9d0274a762025d604202372aef0224d1a901dd2b9f019d6578018b43c3011c9b7b00ef531700e591e50052281c00519a6c003396c2000a5c54
  | 5, 1 => 0x1a25693819ea1ad419e57601195790ca193465c91901af8618b6b3511849e75d183859ba17c5b2fb171b592b16ca91b016b552f5165fe773164c431c163312ce16012bc015f4019d15ea37e515c948f0156fd38e1567c445154ef482154af02c151356cd14f33ed91485a1d3144d9de213ee7a0413e6eaa913b677701329942912f6678712eb57ac12dc87d71162828a1161fbc71118aca910ab93c810a7d7ad10a0801310623020105a54e5104da54e103ab46e101fbfe40ffdec780fd99b380fa4e1410f9074930f199db60ee9d37c0e6eb22c0e2f13790e2ad1030e0164280d8d0bfe0d314b4c0cf157e90cbb1ffb0cb7c8ca0c7a0bc80c661d1c0c5236af
  | 5, 2 => 0x2646b8392640913e26380cfd2616d80625cef41f25c0c59c25b8c13e2577a32c253995822511afce24e2fa53249604dc248671362444d8152435f1ea24096dd4239a9c0122fdb30c22f4247022e0c54522a410e422924969227876fc2274efa8226895a02253d072224cd0b321d9d1e1215c36b82154ba42213b1923210628d8208a39da205e3d7f1ffebbdb1fe06cdb1f724ce01ea4f6651e8d6a651e831ead1e52fe741e52b52f1dd80f071d76cd5b1d424ff81d39a7841d09dcd41cf34ab11ce07afe1ccc15cd1c8a5dd01c5974631bf65e611bc878a11b8af34b1b5ba35c1b52470b1b0170fd1aa59ddb1a88e11b1a7bf9501a71a7c31a6d0f421a285942
  | 5, 3 => 0x348ec435344a4a503447c0eb337d040a32c6ee383276981931cfc77f316f94a0311e7c8031189b6c310b11c530dc702e30c44a21309806d5306871e3302e43bd3023fc8d2fb6f1cf2fb03bcb2f32efc82f2ab0c82ee930052ed820f52ed523242e7c0cc22dd7ae522d9b2d652d8a499f2d5b94662d4a3d202d0d630f2cfec02a2cf4ef6f2cece0472cdedcaf2cae11a92ca0b7992c96c7252c4dcda32c1659ba2b7f099d2b6669692b2a9d692b18045b2b0367d12ac475242aa5fc242a4b24bc2a099fc629fd0cb629bb4243297840202960ea42294a3e7928b678f92881d49d2837be2a279cddda27856867275d568827255bae26f75442266e6cec266ccd86
  | 5, 4 => 0x40b5977740918b8d407ffbc3404d4166400ff88d3e908d943e8beffb3e892de63e7843853e5b5e1e3e47d47b3e4638303e1731b83dee3adb3d7cb96b3d59ed673d2a63c83cc5caa93ca1ac733c8d15ae3c71a8673c41937d3c08701a3b96e62e3b96bff33b7205ca3b520c2c3aeb98dd3ae2b58d3aa7ef133a9c0e0b3a91e34b3a7562253a2fbc353a17e379396f3acf38c18f4438c08c3038ab2e2f383e154e383a59333828fa833824ea56381cf46837ec193837b7d04637b0ce5c377dc63a377acc0e3764ef8c373762c7370a847a36e4258f36c9050b36b6186036929b4836844a393669271535cf688835c9017e35c194ff35521a6d352733f334b14b11
  | 5, 5 => 0x5009b66b4fc309a74fb1a4e84fa0dd334f9d1d4f4f17e9ed4e00ee724dd61abd4db3de2b4d520dcc4cf988aa4ceebcb54ce215db4c921bc44c86511a4c8293554c7db2144c4b2ef64bf878a64b8150c34b3f8fcf4b3e5bfe4b127a404b00f7fd4a9a33444a70ee6f4a58357149df523949b16a6548ca42b848bdf19b48bac11b4885e055486c3a2647f95d4f478f6add4784ac644775da3d4774e54a4772ee6147403bbf471ba7de46610b274659b1d0465417d64645c869461febeb459df49d44e8f53244b2f40744a48645445e9753443927cc43eb9a9143619874433ccf364303ce9742ee24e242edd9a64262935f421b62a1420e95fe4181fb264140457a
  | 5, 6 => 0x5af097e75a84abb55a73a8ed5a4dfb4a5a4c358d5a0cc77559d615c759b022cc59569e3358d9c92658b0fe065889e66c5871f73b57b67e1357a28864579db1bb578f9802578a374556c0811e56ba420756751aa15650935c564a2fd8562aee455617b81055c645ef55902b13555e512755286d7155214cef550cd10c54e713e5547f61cd5475a93d546c80795463ff0354120ac353a6413b5333d676532737c05325a50d531d2ba353118b235309da0c52ed3cec52eb65af52e6099b522572b15206d36051dc7048519425ab519002b5512699d4511c27235119d11f5103850e50f36bc850e1ce8b50dd794250b8d68f506d27ef504383645039a627500d447f
  | 5, 7 => 0x6a10662769dd9fcb6954171069449aa968b09d3368558218677c6d2666e98d0766a3fa426672937e6665992966436e3e662ffbf766230f1a661baf6c65f6cf1c65666f4f6536fa4e6512f8d364ec4368647c256f642dc54a63fbf0cc63d7e6dd62e48db262da3cc062b92c0862a0730a627e1a6362571f436245b7cd621557b76210b74a6178fb30611226aa60deb9f460bdb4d460b67e78609b0c5f6096127f6095fdd8605d2264600f391a5fc664645fc2c76c5f465b225f0a1fee5efc603c5e9d06005e58252a5e495eb15e2e975c5e125d3a5dc8ae9a5d98292e5d6467ee5d592bbc5d48cb565ca572335c9eddc05c5ea3d65c1222845be0682e5bc9ae1b
  | 5, 8 => 0x78c5178c78ac52a578745011782d4be277e2ecb577bd8f20779fc6057758e10977321bfa76b5020f76a19318765bbb2075eee035756c5d1975478a507521af9674cbbc377489d136745f7e0d745a601d73d7911c73cd37a773a83f967344437f72a39520728d54bd725e723c71dfad6d71a1136f719edbcc717f4b1b70e8c8637083e952705073216ffebbac6feac5fd6fd17ee26f6e91b86f199b616f130c416f0766d06f027fa06e9861a06e4cbf906e1752de6dec33566d7b1e896d698a886d6561886d550ea56d45504e6d0aa1be6cf795976cbde6d66c81f6f46bed65bf6bb5d05d6b9134b16b891f136b6e2b076aaac4756a8b8d106a57f4496a355d92
  | 5, 9 => 0x86e87c5286db470f86d8dca886a44a1386224f2485ad9f2184e3adf484bd6b7984a41d4d8475898f8472959f842cbf32840416e282fdaa4e82e7e9cd82d3caa981e07cd081dbe7e7819c54a98142a452813cd9cd811dd268810ca2ab80dd381980dc9479808792357ffe1c7e7f7c9e2c7f6ec7c87f28a2017f1552667ee616ed7eb5d6477eadd6c27e5ca9457de314e27de3046a7db849197daa39967d8415457d701fe87d3d64517cf0d2ad7ce331f27cbbc0487c5af4bf7c54df1e7c4080cf7c277b607bff01ff7ba69b1e7b604bd87b0180d87adddda27ac657fc7aa0eca67a6c10597a4d564b7a35af2e7a2e20ec79537192795069fb78fd1a2078e73368
  | 5, 10 => 0x956420e595288773951fede09511dbe0946fb8f99426c854941c834393eed8b793eca6e293b08bff939e0dbe936afd899320b5d09217b84291e17ca191a1005891981d08914975f590d67f7090d63a3e90cab29d90af85b39038d421903679c68ff6737f8fe8039e8f056c9e8e351ee78df81aaf8de92f0b8dc27d7d8d57508f8d393bf28d194afd8cf8f0d58cd96a688cb16beb8c2f2ebe8c1586e38be19c548bd6adb18bd6185c8b8e72528b838eb38b5989d28a9c84958a4efb098a46ebe18a37c76b89964d9b897c55b3894520d4890b7cb688e8efaf88cc26eb88a663758898f610884aa8d48848fffe881fc1e787edb94c87b0b5148732520a873074fb
  | 5, 11 => 0xa22f025ba211c6d5a20cffa1a1a4b44ba19955e3a18d5e6da107f74aa0bba40ea0b5778aa0a2b246a09708b2a092e66da085711ca07c143aa079b4eea04bc6039ff8f2ad9f68a1989f3004f49f2384a89f0c24bd9ed08dea9eb1f9fe9e7c1bb49e50afa79e43cba89deb97279de48fd79da74d009d133ead9d05a9129cea544f9ce3bf1f9cda0bd69cd238e79c9ec12e9c9e20339c7f000b9bef0a589b80933d9b08a3cf9acbd5ca9ac9f35c9a43af8399f466599999913b99627bb4995cff7e994cf54d9942031b98e4d8e79895198a98248a7598166ad897f7b99097c4dbc5976400689701133e96d0103e96a29e9c962b420395b5aa3695ab5229958132f3
  | 5, 12 => 0xae7afdd8ae76e633ae7632bdae73dcb9ae3bda25ae024dc2ad861c14ad59ecfcad433b0aacebd891ac8fb39cac6f05edac4d5284ac1863eaac051725abbf40b8aba78eeeab7f26feab302657ab0c0137aaa49882aa99039daa85cc87aa7de9b6aa5c8adfaa487b7daa3c2175a9e93df1a9a53a90a99e48f7a993b31aa929c0a8a912f036a8d57e5ba8d237a1a88111baa835d8cba811796da7f0152fa7ef4543a7b7800ba74daa37a71e21d8a6bb2387a6405848a609fd7ba5e1af68a565a4e8a5618896a5456639a53d8231a51e902ba4cfe5d7a4cef0e4a4cac60fa46822baa456f3cda420773fa3c28fe1a3ae2370a34d7977a34cbd4da336aa00a285a896
  | 5, 13 => 0xb8e92388b8d90734b8bd9991b894039cb80f706cb80db8abb7f0e492b7eb53d6b7a806e4b79561c3b783c7a0b75d9de3b740121cb718cb83b70a2e66b6946e6ab65b5a9db633d4c0b60fdba5b5fc7588b5e3f206b5cfe2bcb5951005b5538db3b4f82684b4ef30e1b4e65dccb4e58fd4b4a3432eb4a125f2b4968dc8b4829a52b47e267eb443ed71b3e739f1b386c307b371c3aab2fe0fbcb2a3e0deb2848ab9b266dca6b2567ce6b20cb90fb1e904ddb192c6ceb17ede44b17996f5b128cf21b0d7a25ab0d0c569b0c2b477b0a45704b08fc070b05ea871b03ff729b0197097b0138939afa272d6af9a3b7aaf803ad2af0c1182aef566a7aee206c4aec2f681
  | 5, 14 => 0xc7e27913c7de4789c6c2867ac64a8b5bc5dc49bbc5ce59adc59af74cc50e8a06c5021534c4d678c0c49cdf90c460a183c427f30cc3ab0d15c38a0791c3742af9c350dabac306d826c2f50278c2e14136c2c07ae9c2a4b041c27b7ae8c2580a9fc13761f4c12c12c1c0f8a995c0de2131c096b607bf93584cbf2a8c4bbe914f7bbe7e889ebe6291c4be161b7abe108a12be0e805dbdf9a2aabdca68c8bd63aa25bd1303a8bcf9dc1ebcb897bcbc99edd3bc900f3abc09b557bbb949dabb95b710bb88a2f6bb756360bb22ba34bb1e82cabb1a0bc8bb041220bae68036ba7233a4ba6ba761ba0aa516b9e1937cb9d54340b9a93256b94bd5aeb93381deb912cb4a
  | 5, 15 => 0xd9be8b32d9b50059d98a19f5d93346ffd8cd4967d8678965d83bad45d837e93cd6ad7d2cd651c36dd620771ed5f0538dd5832e97d502649ad4ec6e82d45fe55ed42e94ead4223522d40f0da9d4097c24d406098fd4018773d3eda793d2f24b3ad2eba742d28581d5d2664b42d254c36cd1f243d2d17bbf77d067ffe1cff03186cfdd9f5ccfa3faf3cf6c0b7ace5ca39ece49acb6cdd091cfcd6a698accdecb61cccf4d3fccb95bc8ccaa523dcc45f1e2cc1e33c1cbd2b566cba6cb2acb72dc3dcb48bd07cb27c903cafc715acae8deaecadae37ecaaf1a3fcaa62a69ca4e98ebca42d240c9cfe914c948dc74c9477159c91fdff3c8d55993c866ba02c8298a38
  | 5, 16 => 0xe930b94be8b424b4e7ffe450e7fdf30de75751f6e6e60288e6dc30a6e691ea4fe6744d68e5a89d00e57cb95de556201de52414c8e5019961e4d76bd6e4b9c27be48e6fe8e43aeca3e427ef8ce3adf6c0e3763db2e36222b3e31c1844e30e2f43e30b4a94e307e4e6e2a139b9e2825d49e23a00a5e20a13f6e1fe28e7e19b6359e1596911e1015284e0985d5fe0978cc9e0942f41e043ce32e03026fae0268522e001c997dfa03a31df686871ded293a2deada2f1de8950e4de7fe4dfde26eff0ddc5604bdd5e9908dc82ad9bdc76ec01dc7030a5dc6a68b9dc4aab07dc33a778dc152f35dc0fe1e1dc045b08dacca9c9daa4f516da5835d0da1134b3da0ae3f2
  | 5, 17 => 0xf5e0c561f5be8592f5afce72f58ec962f5631355f55e19d1f54db28bf53ff534f4b2a652f4afda0df47c9a06f43cd3c3f431ce2ff3f8f2e3f3f7abbaf3a97974f391bcb5f35ecaf5f33f8bfaf3055dc3f2e977caf2b12f26f2a845c7f257994ef238abeff20d6e29f1bdde53f194e703f17b8498f1281917f12431cbf06074b4f016dfdcef8384d6ef6c37baef38102aeefb0bf2eef1a65aeee7bdf3eec3095eee9f505cee3045d8ede58435edb86ea6ed80d547ed3628f8ecebbb76ec794981ec64fc7bec36da60ec198860ec1247cdec0735e8ebe185cceb63a4aceb4a0651eb2bd4bbeac53dbeea696e01ea65f37aea2c69c9ea16b7b1e9e63025e9cf7a41
  | 5, 18 => 0xffcad502ffb0715aff890df5ff6bd26fff4b6699ff3065b5ff03427dfefba80dfed79cc9fed67952fea275f6fea1c642fdfcbde0fde521a6fdc15d6ffd9e5db6fd896023fd810b57fd2795f5fc832a3cfc679dbcfbd6274efb0eceb6fac44e0bfa461263fa353005fa167ebdf9f8ccc8f9cc708ff910b925f8da9ed7f8bc8c8cf88c0bcbf8726b74f86c3a55f858be72f825e164f7976b2bf7915d9ff7732ab1f6fe76b0f6f39cd5
  | 6, 0 => 0xc1b28770bdc0e820b52e0810b2c56a00b0a30620b05fbea0b0513520ab3f8960a5ae0680a5425c50a19af1f0a11b0e409d1063809c9118709c790d608fca0ad08bc714b083deb1e0743498b072f58de070ff61306e1bf7806a212960681b73106790b36066da5f0065d7da3062f89f5062f2ed105c3e2b4058fe465056b8507056137be053fdb7b053d2dcf05353e5e0514dc9304cd8d0f04a9ba690440721603d7e92c038afbb30327110c031928a90317c12902ccca4002899bcd025a0a1d022a85e8020b6cf901622b070162288e014fc6f0012bd7e20105459d00dfb8f100d6ce55008d2738007238fe006e62e8005a20ce00326c1b000c61f2000a5c54
  | 6, 1 => 0x1567c4451509f55514fd410c14ef6d5d14d49efd14c2563414abc546149a1db614870aac1485a1d31458fb21144f80bd143561611411d72413ee7a0413dcc97313bdfd7813bb62d01377275b130e81c81304ecec12f3178e12e1a015127edd32126bcac912695a651259773b12406966123fce6e11958b271176efe11153ddcf1141c38710bf218c10b6cbb9106efb541021267e102112421015036d0ffda3820fe6b86b0fb99ff60f8615460f7c6e260f422e6c0e99663f0e77035d0e76891a0e7023560e3b05520e2f13790e28fd9a0dee37fb0de2e4dc0d96cf300d8a78630d6ce5d80d628c630d11beba0cc36e770ca7ba850ca0a5620c678d7c0c4f410b
  | 6, 2 => 0x2208163f21f6eb2a21cebffc21c56a642185dc322168edd5214af3d721343353207d44912001cfaf1fed9efe1fbdc1041fb93f411fb9090f1f8a2f3d1f57c60f1f2bce0f1f1642061ee177821ed6805e1e7baec81e7858141e2d6c101e2761d21de3a0a51dc24d771d6084b21d43eef41d3db5091ce265bc1cd3b5f21ca526cc1c42c22c1bf58f361beb30b51b8af34b1b7027141adabcb61ad032d31a62c4691a595d3e19ef79a019a56393197e6ec9196f1ee6192a54c918b25ec7184a1d881845b2d3183d1b921828492817da745217d08f5317c5b2fb17b9864b173a7eb3172f4eda171b592b16934367165fe773163312ce15f7a3e415ee0f3615da11fe
  | 6, 3 => 0x2cc6641f2c7d9efa2c73743a2c62f80d2c5399fb2c29638b2ba742a72b2a9d692ad312412ac1145c2ab197fe2a1652222a0b91be2a045dd72a044a0f29bd076e2996881a2988f4a6298582612947dff92929599b28fd051928742c3728694fdb28543e852846b1d62809ad9e27db42b227c4abbf27b91a122758644b2742170826ed09f426367594262cbb1825de69f025d7dc9125d550ac25cb6fc82565c534255da87e2539750e251c6d4d25157a3825013f4b24a6d430248671362481ed022457f9ee244a99252445765f240ee6e123ee2ced23e9c98723c96ad723941d5b2374943922fa2c5b22f97e8222d0aef022b1fda822583b17224a02d2221b0c02
  | 6, 4 => 0x395285c73921ccae3904469838fb22bf38f470d438d3f7d838d108ad38bc91da38bc57a638355f5838017cda37ebb3b6377673b33764ef8c373c0a203729b51b371896cc36e4258f36d2a802362be7c5361ddf9f3602a4dc35b3ed2d358c2c8d35809a283552204835368836352aa3553434a24b3421f46e33f026ed33ccde0933ada9fd33a252173385269b332042ca32731c7c321321f331c77a7331b8685a315a125c31568d0c30a95f2830925b2130748fec3051f0f9303c473e30378bb42ffcba192fc6f8942f82bc4c2f64e3912eed2ded2e9ceab42e71a5b02e4cc1e92e3f1a9a2e04826d2d8b6c982d4c41cd2d37aaf62cde324f2cd3ec302cced7b1
  | 6, 5 => 0x449ba07f44999cf14471a124443e8d7143edc5f643dd26074391b9cc438880b2430718c442be05b74299dca04291b0d5428496d34277320a426df203424fa5db421b371641d06c1e41cac38b41a5dcac4181fb26417aee8941652c79415383de4104259a40cf1e214051eb37401bafd94000f4103fd834593fce6ae23fbbd1853f986e383f6310d93f21fffe3ef56ef33ee302ef3e96d6093e7363463e4cf7f93dc55f833dae02cd3d430b043d2120be3c699caa3c4e40543bfd31913bea5b103ba6b5dd3ba04c273b91e6723b76e4a33b6df7fb3b43e0af3b133f053afcc8723ad2bed03a9c9a683a8599143a547f923a16fd953a07fc2a39cc30af39be8708
  | 6, 6 => 0x4df0b5984dbfe9434dae70c04daafabb4da83a984d81105f4d70eb764d2ddc984d21f0214d20e28c4d01c8784cf5d9cd4cf47dc54c921bc44c31ef514bd7f7e54ba6bac14b38b29b4b127a404adae0e14ac360104abc2d084abb5a154a9409a14a919a024a8c00084a6f9d344a4ec00f49cfbdba49b7a12d4957ebea491062da48d60bdc48bdf19b48a92a29489f355b489628e5487fc94d4832244b480fc61747e8534847c3799b47a78d714776c68c47407550472985db46fe4fe846f5bfd246ea479546b4251b46b0fd4046a41d8946a0b1c846738df2465417d645dc8d8145d2da7a45cfb2b645c70ab44576a3ab4557fea745448baa4508c8af44b15d90
  | 6, 7 => 0x565a86705625c89f5601bdda55df436f55d2806d55c645ef556ff8b75551b951554353885532f47f551a2cc85519b6bd54a1ebf0546c80795460e8b75453a17853fe834353f5799353eef37653b63594539f991b5389d78b53767504535b7c9e535a8c1f5309da0c52b15e9c529f45c3529ada1452988ba152928e33526e8b6a51e1c3e751a4585b519e1344515888ad513a7c325133291d511cd19d5119d11f50ebb0dd5097bce75084d2bb505edf2b504e37ed504383645035399a4fb1a4e84f9403b04f7eb5964f7c86524f45f8dd4f3abcab4f36a8fa4f17e9ed4f13b5634ef7528f4ee237244ebf8eaf4e7e3d654e1bb92d4e19fc474e11a79c4e10109f
  | 6, 8 => 0x604ed92c603276586026d5da5fc496ca5f7f8cde5f7a2cb35f3bcd5b5f207ad45ef73f025e85e37c5e495eb15e220fea5e0f484d5ddc3dc15d97614c5d6467ee5d498c765d24e09c5d2257195c73d6645c63cc8d5c5a6db85c2ffecf5c16f0fa5c16ee815bf3f2be5bf08eea5bea8bc65bd0be4b5b89e3d85b642d745aff5cf45ae23bcb5a8c2bac5a8973355a6d71745a4dfb4a5a1b908959b5b70159a5a37959a420e5598b121a5959fbf95903f0ce58e90e9258ca0bdb58b946d658a468ab586fd6e858118ce658040f1e57d7814d57a8c74d57a8497457945add578f3b9f5784aef057739fe057733f9357708a5757436d6c573913f757127deb56fea4e5
  | 6, 9 => 0x6ce311c76c84a0df6c1d5f946b9134b16b891f136b8547cd6b4843956b32d1db6b2d61ab6afe124a6af061096ac63d136abdef546a6591e86a333a206a1dc2d669fab0fc69e22761694cb0af69361a1c69128f7268e8a24b68cd10546886623a681479506760ec6867513ada673f902867341cf76728f69667219c7066b00a00667202b26659e535663472cc6597f6b86561499464f23adc64b0ba19644396d6641b4c9463fc7efc63edc54f63d3333063d316d0639f38666390df69638a0c1f6351d3b3634917dd63231e7a62c64a3e62bc853c62b7dacd62ae53866296fda862657a4161dde3ce61d226a761aa0c746190f019611226aa60e1a5e860d17c1e
  | 6, 10 => 0x7654268e761dbfb97617ad4975e12d5a75d782a17540f246753efa3075347fec74e6ade174d18e8574881f92740f5e8f7400abab73e60f4f73d2217173774c1c7372dd2a7344437f733eeb3b732946597312169672ee339a72e5303d728d54bd727e0865723fd76f72289932721937e57206e5e271f6c46271e1419571dfad6d71c4bba571b1e524719b3353716e3ff1715e2f1b71222c9e70b06abd709a48e47050732170491f2f7011592870006a376fc4a5d16fc495596f99da086f93bac36f130c416eef96c16eb8c4956ea190fe6e72b8436e3c85ae6e111b0c6e059f626e01e3476dfabc486d91828a6d7b32186d7b1e896d6b22986d45504e6cf46a37
  | 6, 11 => 0x7f1d62ab7f012ae97edfe7cc7ed5eef27ed408037e92fcda7df9641c7dcfb63b7db7cc4a7d62a7a17d3d64517d3a78757d31d4147cf0cbe37ce331f27ccd03947c7887547c638a2d7c511e387c308bf87c1ba1ea7c0db15b7bff01ff7be775ff7baff10b7b7bd2df7b6395e07b5ab2907b461abc7b321aa17aed0da57ab2745c7aadb7da7a79758e7a68e2b57a2621677a134c4a7a0f48517a0806a079ae7bca796e87d9795943e078fd1a2078e5bc3778c106e578b5aef678ac52a5787ddb5d787ab3f17832213a77e2ecb5773930c1773843f9772cb68d771968eb770e328a76e1241876dbe08576c53cef76c17a0076ba91a57689d41576575b6b7656d111
  | 6, 12 => 0x8928d217891e59be88d9153788875fbf88256d5b8816085c880cd2f287ffd5a087848a61876a569f8762c3e28757185087095b3786baf5dc86b8da3f868500fe8663bcba86257356862489c3861829418608594385ce37d185afaf3685a0bd708556609f850246bf84db3f7784c5bcaa84646a2284404e5984319e29842c92f883e9d73483c8788683c2805583b83fac83a0c3d38390812e8388a33583608a33834534f083257b62831acfd782ed4aff823124e4821bf4bb8204658181e07cd081d8046e81b20588818a2f9881754c83816e44d5814820f18143d521812df40481003caf80ce9fd380bd0e7780538a1c7fa6dc4d7fa40e6c7f8cc0867f62b421
  | 6, 13 => 0x928fdcb8927d8a18925650e1923b607891b5f40891a64293914a328791049f0890fc5db190e1013490d1eba090a9c5df902dcd7c900a2c4e8fcd28168fc620c68fbdd8338f850bf28f7ee92a8f76baa08f6ec3e68f241e1e8ed5ab748ed211ae8ec841908e9e98308e78881a8e4828b88e3be9d98e083f988e08275d8dce9b868dce35cd8dc27d7d8dbd94928d7e08278d17a45a8cdc54a18cca56bc8c492f988c433b9f8c322c8f8c2210848c12e91f8bed52b38bead2528be4cc038ba4067e8b23584a8ac0bbc18a9467a98a8ceb338a877a328a46ebe18a408c358a297f2e8a138ca88a05598489f7fbc789c0735d89b67d8a89a66cb4893dff18893c8dfa
  | 6, 14 => 0x9db8fb839d9e27fa9d8cbd289d50b9939d3204329d0dfa439d0d29209cb1171b9c888f039c79dbc29c76de299c2736d99c2695de9c1aa1189c1938909bea992e9be339809bae728c9b8d72899b77b64a9b4ff8989b07f8709abbc7df9a5269079a3ce63a9a1fd6439a1089eb99e14a2b99cc113e99c2fb3c99abb96b99897723993dc5af992db4d99910a1f19901af0398aa4ed798a060d3987f61ab9845a47797b7a722979f7eae9799b0bb962f1082962b144795dc025b95d8e88a95ca5a1c95c6ffa795a07ec59564fb5395510287953b45e19539097c94dd9d5394246b8d93f82ea493abd37993989ec4934bd77f9346436093412b5492f4ad3892f15f33
  | 6, 15 => 0xa6507d31a6257e60a6240a6ca5f7f6b0a5cd0572a5c645c0a5a745dfa4e38ca9a4cfe5d7a4cef0e4a4c4559aa4c2fa4ba4aa36bba4a16e8fa47fdceda45f851aa44fcb6ca44d6ddca40e30b5a3ae2370a39174aaa36b95e3a36816dea3332d5aa314574ea313b331a2f61766a2b25658a29da793a289c070a285e7f3a259d460a2403960a1e4e9a8a1da96b2a1704155a16c3686a139b385a11f9084a11cf321a0f4ebbfa0ebc566a0e8ff4da0977373a0724e89a048818fa03a61f2a00365599fd7adf39fcd9ae59fbc9ef99faef6e69fae21f39f24cbf99f0c24bd9ed0222d9eabfa539e5096dc9e2ee3739e25bdfa9e112c7e9de6a8149dc749459dc57b0a
  | 6, 16 => 0xaeff1c2dae73dcb9ae4b5bc5ae3bda25ae212623ae1be28dae09cb05adad38ecad9adac9ad99f853ad7e9473ad675019ad55f269ad4ada1aacffce0dacf9a60eacf73a6bacd8c130ac8e6261ac6dc0fdac1ee57fac1e24faabd43452abbc49f7abaf0cbcaba8b76eab8006afab5779b2ab4c8ad7aafe1f05aad60166aa848fd7aa01a6dda9d54d44a9a59529a9a53a90a9781364a96fda97a94c0af5a90e732da9079248a9037209a8e73a75a892be35a84b4d93a837ee2aa835d8cba81638a2a81565afa80615cca7e5cfe1a7be4e76a7bc45b1a7bae2b5a7b173aba75864a0a75381a5a711acc7a6f535a7a6ded06ca6d9b773a6c95edfa693ac6fa65f6e00
  | 6, 17 => 0xb8bdc4ddb8b80b67b891f26ab859688eb81feb8cb7e63746b7c77d0eb7a806e4b7795a3db7625c80b75afbb1b751b9acb72cff12b70a2e66b6fe90b7b6fe2c7fb6d09dd2b65ac316b626eda6b60983fbb5daaa3eb5da73f7b5d0bb12b56b9880b511444eb46ed377b4399b8eb3fe7b55b3c969a5b3aa9ef6b3983631b37fd439b371c3aab2daa725b2ca0451b2bbf311b2b85cc1b2b25d85b2a397e8b28523d3b282bf34b27df39bb277edbdb221adaeb1ef0574b1baf451b1ab065fb1717a88b15e4747b1318e40b11c7d80b104dc88b08de210b0306cc9b018361bafffe4bbaff53db3af8a0ee3af860aeaaf76c5faaf4c5047af253e63af170be7af02a381
  | 6, 18 => 0xc38a0791c3657247c31f4212c3176c84c2ddb837c2c07ae9c2a02c0dc2513b85c22d25ecc216282fc1d63109c1d1c275c1b25c66c16b9092c1557cc2c0dab955c09f887ac02b3da5bfeb2160bfa54e06bf51a549bf452da0bef7a065be2b87b8be108a12bdf8ab5dbddd72fabdd0040ebda8a905bd3900e2bd2a4df6bd0b37e4bcf9dc1ebcde0249bcbc36e3bca4ed06bca2d123bc865b24bc60ce74bc24632fbc15134cbbf5bbecbbd0492fbb77394abb3e54ffbb2a6d63bacc569cba872ebeba6ba761ba4c0f55ba42b611ba225e3eba0c625bb9f737b6b9e8d267b9e4f4e0b9b4741fb98a0a69b985009db9844959b95db8ebb920f3aab8f6067eb8be390e
  | 6, 19 => 0xcd6708c2cd39c765cd2b8a7cccc89d52cc7481eccc6a28b0cc62bbf6cc46b8eecc2dfcbccbd69ce5cbcf4e01cb969148cb48e83bcb3c16e2cb2974decac63134caafa204ca4432e0ca37430dc9f5e5c5c9cb47ebc987905fc96d1838c93f3e2bc932fbcfc908b568c8df5367c8ac770cc88cdd75c834912dc804d00fc7eccc91c7bf0393c76a2f79c762af4ec7110009c63a11c1c62d303cc5e31862c5bdfd93c5af8db2c5a3ae04c5763d23c5626eb0c559cacbc555a841c53d8c08c5399f1ec51f3eaec4ffdb04c4c485b8c47645bdc46f53dbc44398a1c4393fddc428c8d8c425553bc41a1855c40eaa68c3fca8fbc3debbb1c3da31d1c3c8a28bc3bfa4c3
  | 6, 20 => 0xd8536ba0d7efff10d7d90153d7c2ee4fd7a900cdd78115e9d775358ad733c09ad6b34f7ad69d9279d63fc7d1d6287913d5dc1de8d58c2cd4d5813e7bd57680fad5199fced4eb0ebcd4c965a2d4b0e41dd4af6e71d4935654d48c2794d4288902d420e3e7d4155addd40006c2d3cbb645d391f1cfd38d051ed37cf448d3514bf8d3418e42d2a195ead2664b42d265aa47d1fd94a8d1e35a86d1cc86f2d1932253d0fa2656d0d5ddced0d157b6d0b7e329d0a61bdcd09a13ced0917d70d0515167cff923f1cff45cc6cfd41006cfaac46fcfa8b546cf7ee534cf785167cf4d643bcf4cbd80cf054fc3ce6f2b3fce51c194ce4d370dcdddf4eccdc17eedcd8a7836
  | 6, 21 => 0xe0eb83bbe0dc44c2e0cc0659e080e14be0350a2ae030e0aee020d30adfc71524dfb26d12df4cd23ddf0f9110df0dcb2cdef4de06dee69d30dee43b32ded435eedecd4c65dea22c8bde9ee2e2de9890adde971f2bde77fc77de6f5030de5a7b44de5a4849de468d6ade36a013de348b6fde26f9f0de1cd909ddfd62dfddf3d8bcddafa5b5ddaaac49dd90ba0add81dcb7dcc3d2acdc82ad9bdc776e45dc07e25cdbc7c114dba11725db79ec3edb414ac4db29c1d5daf79778dac2b428da87dbb5da5f1659da548d51da3e0ab0da36196ed9e55a38d9b42f34d98186fad94700ddd922f6eed8faa5b2d8d2e58ed8c79377d8c3a632d8a89942d8941afad8737b3e
  | 6, 22 => 0xe9a8a9b5e93ed79de926e1aae919ed6ee8e8d05be8bd0804e88e90bce8837d25e86a94b3e8447054e83c9a5fe81ac75be7f0f2dfe7ea8010e7b2acc4e7b08ef1e6cc669ce69f2c6ee6995140e67bde71e6574a84e6506356e6263285e6135f1ee608eb82e5955035e5734da4e563fa1de54bdee2e547c4e6e53b2a8be4f3e996e4bcbf85e48a8095e4784961e4763a55e45d2a7fe439b1c9e43552a9e418dcaae3f4c537e3f47d4ce3eeff18e3e48421e3bda8dce3b06537e37e8ee3e37234dbe32707bae2f7df9de2d45c5de2b06c39e2a11c56e28c7079e270c22be25ccc7ce2354b11e21b08ede211023de1fe0729e1fd487de1f8f26de1e36640e186cacc
  | 6, 23 => 0xf4b040a6f46e62fef42ca7bff4070372f3d4b586f37132a9f36ff85cf2e39a93f2a6c913f254c4e2f237a8edf1eff7b3f1ebed43f1dc9d60f1c9c493f1c8b647f180d3eef1766fedf14d1ceff11a11e5f0b9db06f0a01b43f06b10baf04ab4d9f02704c5effac9d4efd795b2efc7e487efb05c7bef9f5587ef9ccd54ef7bfe33eefb0bf2eee5d012eea3818fee986c29ee76aa6cee475ccdee305f10ee288b79edd4f3aaedcc9347edb86ea6ed6437e8ed54e805ed507f19ed421d77ed385e7bed2474e0ed202a5decf4f036ec198860ec16c0f4ec12837aeb9f4f6aeb8fab93eb8f2a81eb6a31beeb0a930ceabcd92feaade7e0ea4d81d7ea274c68e9e3bd0b
  | 6, 24 => 0xfe2abab7fdf1144cfda5d19dfda28d29fd946d8cfd6ebdc5fd3b7238fc7d9042fc6e2d39fc5bab67fc55c88dfc084311fbb18e4efb88ef0dfb0f75cefadb820cfa8a66e5fa6469a4fa5035fbfa483469fa1933f9fa1139a2f9f82bcdf9bda5b0f99d597df975dc0cf95670f4f91140acf8f5b873f8c23d48f8b7e3d3f89ca115f8791e47f86c3a55f826bdbbf823fef6f81fa5a0f7f87894f7f7adb7f7e59e44f7d8e8e5f7c11258f78ba577f783c080f7354c07f72fb610f6f995def6f42afaf6f39cd5f69f1de6f6062c82f5f7e34ef5f2c7b9f5d4d24af595a21ff5744e06f5627a6af54eb6f4f5491830f524a83ff51a4ecaf4f98a48f4c6adedf4bbf039
  | 6, 25 => 0xffe5ed26ff72f83bff6b82d9fee76a07fe9c51d6fe5b9cb7
  | 7, 0 => 0x2a8e380129ce8d8629a0c48829116a51287d5e91282fd15627f7ce2327914ea726e19bf92616333a240ee6e123f7e92423941d5b2318092d22bc7a4a21de4b082156b4951fab471f1f7033c91e8492181db20a241b02b49f1af698e819fcdcbd19e066be19ba1ec416cbddfb167dd83815aafbc61579f72615118c4414bc681a14b23fdf14abc54612a80b8811722359115886ef0ffda3820f7bb9480f49110e0f4215a10e7023560dff79080d8a78630d2f80320b101f820a53b1a809e86dfb09c790d60909185606a6168f06619de20641460f062b20790612cec7058fe465053fdb7b0514ee4f049d523e0352024a0301517902a510990144182d008dbb48
  | 7, 1 => 0x55ae3e4a5580c9555551b95154ddcc1a5406ddd253e95e62532edde452247391520a4c404f45f8dd4f36a8fa4e9c2b0e4d81105f4b8a6aaa4b5bf3624b0f74944ae581bd4a9c291149b9123c4970cc8e494c888f4807f37a47e3055c462662154617139e45e89c5645dc8d8145812a0a443e8d7143aa6ef042be05b74216cb1f40c3c813407063f93f144ed93d3837b33c699caa3b28c1d23b04b7e33adc66a7399bc38338551ee137bdd50336cccfb1365ed8e43654b14c3602a4dc35ad773a3587aec635330ced32451a56315a125c312b9b1430e710b830d6ffe22fbfb5e12f41e4922e6961b52deb890a2db05b7e2d532f8b2c267a9e2b3f99ab2ac1145c
  | 7, 2 => 0x837dbab68338758a819f81f981607a198112a54380538a1c7fe9b84c7fa40e6c7f1f75fe7ec1478a7dd7502b7d912c127cb1d1a97c1ba1ea7b0c15be7b00d6f17946e4da78fd1a2077af344e7749853a759fbe6d758254c2752a9aed74126c6673d4318673774c1c7234d19e71f6c46271c84d1a7167d63b704d23286eef96c16dfce96c6dc906ee6d13ab906ce0611a6ce020e06c7b909a6bf371d96bca2ef06a9a7a28697534116837ce9a67d2fe1a6779fa3d67219c706631b1d6643bcb12638866ec626ee82d60e5074d60d0de43603106125f8491825f507eba5e5f51375e30d9ef5b9f66a55af420615ac8c95f5a4dfb4a59b5b70157be753e573077e9
  | 7, 3 => 0xb7e37ecfb7a806e4b79f8e82b751b9acb7009315b587319eb56b9880b49d7906b4931f91b37fd439b1c68c13b1c4b535b0f9a4b5ae73dcb9ad1c22b5ac6dc0fdac515e29ac3f49b5ab087c5aab028499aa738359a8d480a0a892be35a86fb020a835d8cba8076183a7be4e76a7a8cba9a58c2fe5a50cf6aaa3ae2370a38c974ea30461a09fa9b1759da04c4f9d28767c9adb565a994ca46b9929642998fa57c198e7d3eb97945ce79727f45996166340958f6af2946612fe935188d792ce85cf928010ea91de7b0e90253ae58f6d2d8d8f21860d8eb098a68d56c5b38bed52b38ba6cd838a2872cb89bd03a787659d5886e3004084db3f7784b26fe584546d54
  | 7, 4 => 0xe69c076fe5543860e4de95fbe412e5d9e36264dde34b7d3be3477942e2e6acbbe2354b11e14790c3df321008df139509deaec489de5a4849de30f886ddfd62dfdcbcbfbbdc9e6a1edc5b3683da8bdfaeda270f2ed975ad84d8bda17ad88393c4d8310eedd807c374d7c2ee4fd6b34f7ad61b42b8d4ab1eebd4683e24d3887c6dd1e789e0d1e22b2cd182b960d134b39dd0d157b6d08351f3cfd813ffcf99e309cf73437fcef53eedcea5639bcd6708c2caa52767c8a932b8c660f9f5c5acfdc7c532dce7c4999bc2c400a038c20ac5b3bff10942bfbf85dbbf04180ebdc0bc7ebd5bebfebd52b618bd1ea264bbd776b4bbacd8dab98a0a69b970fc94b83c4765
  | 7, 5 => 0xff78601fff34a24cfd31b98dfc9b85adfc4d7feafc1c99c2fbf2f866fbc9b57dfbaaa276fb710033fb6b3818fb2154dffb1f86a4fae6c8c2fa8c0fccf8333900f7ce6880f72122fdf71d06d6f6af1dfef1ebed43f105df13f04eb8d2efe9e852efb05c7bee03d179edb8d4bbed387f54ed1d4acbec4c3155ec224d2aeba23452eb9f369fea5d9077e9fccae0e9f8bff7e9475e4de8d5bbe9e874b84be8457dafe7827e65e772f5bb
  | 8, 0 => 0xef3886a8e9475e4de2354b11ddfd62dfd975ad84d0d157b6cec1e1d5cb56f506bcaa8a54a7be4e76a2db35a4983672419426db4b8151f4be7f3856a27bde9db26bca2ef067219c703c6da0a33c08d0233b576e7914f99a1c058fe46505616d1d
  | 9, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000fffaf500000000ff000000ff00fcf00000cc00aaaa000000aafaf000000000cccc0000ccccaa550000aa55
  | 0, 1 => 0xaaaa00005555ffff00000000fcf40000cc44aaaa0000aaaaffaa0000ffaaaa000000aa00050f0000ffff55aa000055aa
  | 0, 2 => 0xfffffcf00000ccf0f0f00000000055550000ff55555500005555333300003333f0f00000f0f0cc000000cc00
  | 0, 3 => 0xaaaa00000000fef00000ccc0ccff0000ccfffff000000000fa000000fa00ccc00000ccc0ff0000000000030f000033ff
  | 0, 4 => 0x55ff000055fffaf00000aa00ff00000000ffcccc0000ccffffff00005555f0f00000f5f5005500000055fef00000ee00
  | 0, 5 => 0xeeee0000cceefefc0000ccccfefa0000eeaaa8a000008800330000003300ccdd0000ccddcccc0000cc00ffaa00000000
  | 0, 6 => 0xf0a00000f0a0aaff000000ff00aa000000aaf0f50000f0f5f0f00000f0fffe000000cc00ffff0000005500000000aaaa
  | 0, 7 => 0xfca00000cc00fe000000ee00cc880000cc880f0f00000f0ffaf50000faf5ffff000000ffff000000aa00faf00000faf0
  | 0, 8 => 0xfefa00000000fef00000cc0000000000ff00bbaa00003300aa0000000000faa000000000fef000000000fe000000fe00
  | 0, 9 => 0xf0f0000000f0333000003330f0f000005000eeff0000cccc0f0f00000505f0f50000005550f0000050f050a0000050a0
  | 0, 10 => 0xf0f00000f0c0eeff0000ccfffefe00000000cc440000cc4400ff00000000aaff0000aaffaaaa0000ffaaf0f000005050
  | 0, 11 => 0xfafaf0f00000f3f300000000fffacccc0000cc88f0f00000ffffffff0000ff0000000000555500000000ffaa
  | 0, 12 => 0xf0f00000f0a0331100003311cccc0000ccc0f0f00000a0a0332200003322eeee0000eeee88aa000088aa333300003300
  | 0, 13 => 0xfcfc00000000faf0aaaa0000a0aaccdd0000ccffcc880000cc00f0f00000fff0cccf0000cccfb0a00000b0a0
  | 0, 14 => 0xffff0000aaaaff000000ee00f0f00000f0f5fafa00000000f5f50000f5f50f0a00000f0af0f00000a000f0f00000f0fa
  | 0, 15 => 0xccc80000ccc8050f0000050feeaa0000cc88ff000000ff11ffff0000cccceeee00000000f0f00000fafabbaa00000000
  | 1, 0 => 0xfff0555500007777ffff00000505fef00000fef0ffff0000000ffffa00000000fc000000fc0000000000eeee
  | 1, 1 => 0xcccc0000cceefafa0000fafaaaa00000aaa0f0f00000aaaaf0f00000c0c00f0f00000f00ccce0000ccceccee0000ccee
  | 1, 2 => 0xeeee0000cccceeff0000eeffcc550000cc55aaaa000088aa00ff000000ccf0ff0000f0ffff550000ff55550000005500
  | 1, 3 => 0xfff00000fff0f0f00000f000feaa0000feaa0f0f00000c0cffff00005500ffff0000aa00aaff00000000ffff000000aa
  | 1, 4 => 0xffff0000050f000000003333ffcc0000ccccee000000ee00ffee000000000f0f00000a0aeecc0000cccc11ff000033ff
  | 1, 5 => 0xf0f000005555fef00000fcf0ee000000cc00ffff00000003ffff000005000f0f000000000000000000fffcfc0000fcfc
  | 1, 6 => 0xffff00000005333300003330cccd0000cccdfcfc00000000fcff00000000f0f00000ff00ffff0000ffaaccff00000000
  | 1, 7 => 0xf0000000ff0f00000fffc545400005454faf00000eac0555f0000555ffaf00000f0f000fc000000fcff5500000000
  | 1, 8 => 0x555500000000fefc0000fefc00000000fffcf0e00000f0e0faa00000faa0f0f000003000f0f00000e0e00f0f00000a00
  | 1, 9 => 0xf0f50000f0ffa8aa0000a8aaf0a000000000050500000505ccfe0000ccfeeecc0000eeccf0f00000fffafaf00000fa00
  | 1, 10 => 0xff000055ffccaa0000ccaaf0f00000c0f0f0f00000f050f0f00000faf0f0f00000fefefefc00000000030300000303
  | 1, 11 => 0xf0f00000a0f0f0f50000f5f5aa8800008888cc000000cc8800550000ffff00000000ffccffff00003300330000000000
  | 1, 12 => 0xcccc0000cccffaff00000000ffff00000303ffaa0000eeaaff050000ff05ffff0000ccffff5500005555ccff0000cc00
  | 1, 13 => 0xf0f0000000feeaa0000cc0000000000fefe555500000055f0f00000f5ffaaaa00008888110000003300dddd00000000
  | 1, 14 => 0xf0f0000000a01155000033fffffc00000000ffff0000030000ff000000aafaf00000f8f0cc440000cc00cc000000ccff
  | 1, 15 => 0xfefe0000fefef0f00000005000fe000000feffff0000ee00f0f00000f3f00f0f00000e0effcc00000000f0f00000f0f3
  | 2, 0 => 0xff000000eeccff0000ccccffff0000faf0ccff0000cceeffee0000ffccff010000ff01f0a00000ffaaff0000005500
  | 2, 1 => 0x22000000220005ff000005ffff000000fa00ccf00000ccf0ff000000ff55faf00000aaa0ff000000cc00aaaa0000aa00
  | 2, 2 => 0xf0f00000f5f0111100001111fdfd00000000ffff00002200ffff00000202ff000000ffaaf0f000003333bbaa0000bbaa
  | 2, 3 => 0xf0f00000f0c00000000aa00ffff000055ffff000000fe00fff00000ccc0ccee0000ccccfaf00000c8c000ee000000ee
  | 2, 4 => 0x111100003333f0f0000000ff01ff000001ff03ff000003ffffff00000101ccc40000ccc4f0f00000f2f2555500004444
  | 2, 5 => 0x330000003333cccc0000cc44f0f10000f0f1f2f00000f2f0332200003300aaaa0000bbaaffcc0000ffccfafa0000aaaa
  | 2, 6 => 0xf0f00000f1f100000000ffeeffff0000000a333200003332af0f0000aa000f0f00000f0acc0f0000cc0ff0f00000d0d0
  | 2, 7 => 0xffff00001111050f000055ffffff00000033abaa0000abaa33330000332200fa000000faffff000000110f0e00000f0e
  | 2, 8 => 0xffff0000f0f0cccc0000ccddffaa0000aaaaeeee0000ee00fff500000000010f0000010f00ff000011ffffaa0000ff00
  | 2, 9 => 0xfffa0000fffaddcc0000ddccffff0000ffccfff50000fff5ffff0000fc00dd000000dd00fffc0000fffc554400005544
  | 2, 10 => 0xf5ff0000f5ffff000000ff33ffff0000fafaffff0000eeccfac80000fac8ffff0000fff0ffee0000ffeeffff0000aaff
  | 2, 11 => 0xeee00000eee0aabb0000aabbf5f00000f5f0ffdd0000ffddff030000ff0300ff000033ffffff0000eeeefcff0000fcff
  | 2, 12 => 0xcccc0000eeeea8a80000a8a8ffff0000aa88aaaa0000bbbbaaaa0000a8a8005500005555dddd0000dddd0000000055ff
  | 2, 13 => 0xddff0000ddfff0f30000f0f3ffff0000fffcffaa0000ff88dddd0000cccc000000000303f0fa0000f0fa020200000202
  | 2, 14 => 0xffff0000f0ff113300001133aaaf0000aaafeeec0000eeecaaff0000aaaaffff0000ff55fcfc0000fc00ffff0000fa00
  | 2, 15 => 0x575700005757000000000055fdfd0000fdfdffff0000ddddfca80000fca800000000000f010100000101aa880000aa88
  | 3, 0 => 0x11ff000011ff000000005500ff000000fc00000000000505110000001100cdcd0000cdcdffff0000ffeef1f10000f1f1
  | 3, 1 => 0xfffe0000fffe000a0000000a0000000000aaaaa80000aaa8fff00000faf0a0aa0000a0aaffff0000fefef5000000f500
  | 3, 2 => 0xffff0000f5f5fafa0000faf0f3f00000f3f0aaaa0000aafffaff0000faffcccc0000ffccfafa0000f8f8000300000003
  | 3, 3 => 0x555500005500ffa80000ffa8ffcc0000aa88002200000022fcfc0000a8a8000000001111ffff0000a8a8000000000033
  | 3, 4 => 0x555000005550003300003333cccc0000ddddaa0000008800eeee0000eecc003300000033ffee0000eeeefafa0000c8c8
  | 3, 5 => 0xaa000000000000000033000300000003000055000000ffaaaa0000aaa0ffff0000aaa0abab0000ababfff00000fcf0
  | 3, 6 => 0xaaaa0000aa88550000000000ffaa0000cc88000500000005fecc0000feccffff0000fcfcfafa0000fa00ff110000ff11
  | 3, 7 => 0x5577000055770000000022225555000055fffaf80000faf8ffff0000fffaff550000ff00050000000500a8000000a800
  | 3, 8 => 0xffcc0000eeccfff00000aaa0001100000011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8020830200c0e60600800c0a0401980802003
  | 4, 0, 0 => 0x28401809405814081f4070143c0c401074180740e06c340c40286408134070303007402830301740705818074028540214407044020840280826124028302409402844200f4070141a0c40580414094
  | 4, 0, 1 => 0x5808020a402808182b4070445400412844520c40286418184140440200405808022740c898200c412844480c40c810180a4118140813402888020f401004142140a8040607402808201340c880020c4
  | 4, 0, 2 => 0x70d002004020303e074128cc020c411814080c419008180a402808200c41884402004088041e07402810183040a8bc060740704410124058b8040a4070145a2c4028081812407044020040701426184
  | 4, 0, 3 => 0x28540203407044001240580814124070e0020840a8400607414014080c4028083a0c4070dc020841284402134028b4081f40100426074070142c0c40a8046c35400830120740a80c240740704420084
  | 4, 0, 4 => 0x880410174140147e0c4028303e184070f8080c401004180740a87406074028087a0c407004103c4070ec020041d01018074070442000405808200a4070e4080c402808520c40280426094028103e134
  | 4, 0, 5 => 0x702c080a40589802434028540612402808340c4070540208405908020a42080418074070e0020040e06c200c417008180740a80428074070dc020040e100020c4070447a084028545e03405898021f4
  | 4, 0, 6 => 0x1030240740106c200c4070447a0040880400174058087a0a4029040213420008020c4028542003402810184540281018434028b80413407004003c402854880c4070141a134020300e1740280802134
  | 4, 0, 7 => 0x1404402084010401807402928021f41d014080c407004104940701026074070540200402810261740700410484028441e1240c810180740291c080c420900020c4070148c0c402918040c41284418124
  | 4, 0, 8 => 0x28543a03412844200c4
  | 5, 0, 0 => 0x1d044020329a83802521e0d541c0508840a2a0e0294026125070145a040628380a4f06049450050604878a0e02844264e5070149a0109a8380a111504d41c34008300ea0e058044e3c5070447a0a10a838224c0601d40a010612c2ea3a0a80418075
  | 5, 0, 1 => 0x2808220109a82c0a020082941c050080c78a0508804185d514014225c06296c18120385d4b4190884026a05110043e59502854020c2c288c0a1506049462050a80418a0e2b804180750889018070ba8380a112b0314aa400880418a0e02854a8135
  | 5, 0, 2 => 0x70142201002838c80c0901d40a150090c26a0e028e0200c5028e004100628380a150618d416020083014a0e08988c20750701418601e28700a110613942a0c0f8480ea0e14830780750e044200c03a838222f0601d422010601cbea0e02978020c5
  | 5, 0, 3 => 0x7014226b09a8380a220803140a3d060f02ea0b088044e175029a8200c0ba81422690605d41c053403056a0b140447a0a507014182b1e28142a1d0605d41c110083000a0e0299c7a0c507044186603a8142a010991541c11328300ea000704402084
  | 5, 0, 4 => 0x71c4020c03a8380a371e84d41c053800418a0508804266f5028dc02130ba8382a1d0601d40a15008d818a0508804186e50702c222905284402521a85d4741106048a6a0e058447a2750719c020c03a8142a10060c141c0508804daa0e02844d80c5
  | 5, 0, 5 => 0x70dc021303a838f811008314f605089e826a0508830c017507014f20109a8a0220c0901d422290601c2ea0e1e8307807502844f00c15a8144c010607d4ee050887c56a0e3b004183c507014ea01062814e8730083140a110080c2ea0e0284018725
  | 5, 0, 6 => 0x2a10020c0ba9dcec110087d41c11061800ea8302844200c5410142210062814220c1585d41c811c00418a0e02874263c50e01422130928382a010508541c110080c0ea050a8041880507014020c3f283816113f82940a0200830fca0e02844fa0c5
  | 5, 0, 7 => 0x14014200c1e28c40a110084d41c05470691aa0546004183052d064220c302839161d0601d41c050084d14a0e02950183c50701422890628380a114403141611008282ea051c0042617508804180743a83880110083141c05089890ca8502844020c5
  | 5, 0, 8 => 0x70e4225c06296c200c0385d41c110e83126a2302854200c50e248020c03a81444010985d41c910880520a111e8300e175070e0021303a9d822010605d41c052804026a0e42004180750284402132c28380a114783141c052784018a0e05898020a5
  | 5, 0, 9 => 0xa805320c03aa602a010601d40a110e84c2ea0e3204018075058a02a0105283822970981d42a100607c0ea0e408443a0c507014080c09a8380a114b185432150084c0ea0e028452a0c507014221331a9683211060ad41c051303024a0e0887528075
  | 5, 0, 10 => 0x70153c5c06281422540605d41c15009486aa0b028547a1f500054020303a0393a110082941c052d8f418a0e1b8f4180a5070146e1d0628a00a150604941c01062700ea9b02854020c50702c2a0113aa6816110090d438050d80418a0535004a2175
  | 5, 0, 11 => 0x5854021f03aa9c0a110083153e740d80418a05089e818a65029e418120ba8380a150080d41ca508a9018aa302844021351d044200c29a8380a0c0928941c051c25c18a0e05845420a5070443a1303a83816370504941c050883140a7b0727d020c5
  | 5, 0, 12 => 0x488142a010fa83802135501d416050100418a2802844540c514044200c03a870221d0601d41c051000418a0e028d0021350c844181254a8e80a150084d41c112a0300ea1c02aa002135070142a0c3028000a040605d01c15148300ea1c02a38028d5
  | 5, 0, 13 => 0xa875600c03a83822ad0601d41c055780418a0e40804188d50702c700a0928142a3d0605d41c050084c96a052d84c2417500038080c03a0380aae5683141c050a83056a0e0295c021355601422010628380a380e83140a260083086aab02844020c5
  | 5, 0, 14 => 0x7278181203a8380a040602941c375200418a0e028456a0c507014c813092ad022010981d422010f81cb2ab308874180750713c021303a8142a1f0984940ab2008308aa0e028a4263c50e014221009a81432150e83156239088043ea0508804265f5
  | 5, 0, 15 => 0x702c22010428380a670084d41c055e00418a0e02a3802bb5201d022010628387210060f141c0b5d00414a0e0887418b95070547a0c03aae00a150084d56e050880418a0e0284426665071d82a010628380a113284d446150084c0ea0e0284418b65
  | 5, 1, 0 => 0x7014660c0928380a110613941c053880426a0e608041807507014222a0629681c050203141c050083180a3a0a8040607502844340c43a814e801062fd41c055f00418a0e029cc02bd5070142a1d09a8380a260803140ab41c00418a0e02ae818125
  | 5, 1, 1 => 0x3d845600c03a83816c40082941c056180418a0e0287418aa50704402901aa8380a152a031450050884c24a05088a426175070147a131e28380ac2060ad41c052803024a771c844201f5140146e3d0628cc020c0385d41c0b4580414a0e02844d2135
  | 5, 1, 2 => 0x1c844200c0ba83822290981d40ac60100418a0e058dc200a502844020c62a8700a113483141c111780c0ea0e3b22c020c50002c040105203816110d02945037008300ea7408830240753a06c22100628380a3714831450050a84018a190aa90020c5
  | 5, 1, 3 => 0x7014ce5c0628e82a0c0901d432110803152a5b0e8300e1752d064222909a844340c0385d41c0b1300418a9f3a0041807500014040c09201568110e83140a110084d0ea000704402004029e4200c0ba8380a4f0e83141c050884cc0a0e0284018a25
  | 5, 1, 4 => 0x702c701005283822cb0601d40ab43980426a052d8402617502809940106281404620083141c640e8300ea056480418175070147029062814223d0985d41c056400418a23088058e07507015080109a8543a0c0f81d41c050884c56a0e08a903a0c5
  | 5, 1, 5 => 0x701422016728393c100601d4380b0880414a0b14334020a53b81470010fa838223d0981d40401060280ea0e029902013502854021f1aa838ec110084d438050083198a0e01004180750880426070ba8700a11060ad40a150807c26a280284418635
  | 5, 1, 6 => 0x3b044f40106283822012881d41c056900418a0e08a20a435502854020c01a8c40a111503141c050e83078a05688e0020c50001432040620a00acd0604941c9f0d83024a0e02804269c50e014020c6828380acf0083141c37008300ea3a0887418535
  | 5, 1, 7 => 0x7015a80109a8380a3308031462050880418a0e05844b80a502b4c020c0ba8380a112a04d41c050a8a426a0e440307807507014703d062814d4010621d41c055d04018a0e05828243c5140443a0c03a81470010605d40ab4008311aa7702888021f5
  | 5, 1, 8 => 0x2808360106283922110094941c0b00828fca0511004181752d094220106283822d60601d41c38008300ea0e02b543a0c514014221009a8e004010601d450051a00418a77028443a1f507014a01006281422010616140a190a8f418a0c090f00e175
  | 5, 1, 9 => 0x701422ad09a8380a0c091f941c114b8300ea5a0c8e0020c53d83880110628a02201050854e811080300ea050a80418da56c814220c6c283822100635d4000e028102680e0284418635070e42a1006283908400083141c055725c18a0e0880400215
  | 5, 1, 10 => 0x12844020c54aa080a113f831400050104018885028441812505844020a6da854020c038c141c051e830e4a0e02890183c507088020c03a814221d0605d41c110089c42a6a008300e1750280418720ba8380a6a0604941c11018480ea0520988020c5
  | 5, 1, 11 => 0x702c022724a8393e400083141c11008d86aa0e088741807507015bc010628380a385083141c051a0a818a0e00830e40750284418126da8e82a100601d41c050a8f426a11440300e1750701422626ea8380a9e0984941611050482ea0508b7018175
  | 5, 1, 12 => 0x7015820109aa7c0a740d03141c051a00418ae208ac0180751881422010fa8e93c010601d4b4190887418a3a02854020c5708142a0109a814b60c1585d41c0508b8018a0e088a814215070147a0c55283922114804950405088f418a0e6f80418075
  | 5, 1, 13 => 0x702cc801052854f4010601d41c110082842a05088901817505854021f052b9422010601d41ce40880414a0e0d844fe0c5140147a0c1e28380a64060ad41628088044ea0e71844200c56c8142a0c15aa0822010601d40a150607c56a0b2d80414175
  | 5, 1, 14 => 0x7044480c03a8381610050f141c910895120a0e0d8447a0c507140021303a8380a113118545001060f00ea2808840180a5140146e0109a8380a1117831450056684018a0e4f86c200c5029d02213092b9822010601d40a415200418a0e02804184b5
  | 5, 1, 15 => 0x702c22010028a00a11060ad41c050612424a0e1c844201352d0642224062840183c0385d41c110eb380ea0e458042607507014220c33283816010512541c5b060480ea0e02845ce0c511854020c03a814221a0985d53e053a00426a0e3b190020c5
  | 5, 2, 0 => 0x702c2a0a09283822100181d41c05089a418a9f5a204020c50289422010628380a10061f940a010602812a0e4f0741807502854021f10a82c50110082941c050a87418a0e0284418e9507044341303a8700a8e0604940a02008300ea050aba002135
  | 5, 2, 1 => 0xa83024070ba8380a370084d41c054f04026a0b0884014175140447a0c03a870221a0601d432111203152a0e08804a435502808020a09aa140a110803140a7900830bea0e0aa20180750284402511828380a020084d41c0b088044ea0e029a8200c5
  | 5, 2, 2 => 0x284402ec0ba83816111502940a113f8302ea0e488442090502a38e80146a8380a0146b314ee05088f43ea0e028441860518814680106283822290601d41c057580418a0e028440203507014c4ea1e281422100636d4000e028303080e028e0340c5
  | 5, 2, 3 => 0x580822010528380a380084d40a380100426a0508804180f507015080106283816c30082940a13090f02ea0e6a804180750e044021303a9d0221d0601d41c050a89018a0e02a2c3a0c5028e0020c04a8c422010508541c11770300ea050880418ed5
  | 5, 2, 4 => 0x704c243c03a8380a114b84d40a020883024a0e02845e213505854020a21aa6022010f81d40a740884026a05130041817502ad0e6010628380a110ea5141c0508bc018a0500831de1750704402ec03a8700a920083141c0b0880414a0e089fc18075
  | 5, 2, 5 => 0x700418ef03a838b6100601d41c051989018a050a80426305028541843092a600a150083141c051100426a0e02bc8020c50e0147001062838223d0601d40a6a0084c2ea0e3b044020c5070146e5c0628e82a1d0601d40a11313a82ea19088a418a95
  | 5, 2, 6 => 0x7014221d09a82c6e010505d41c050803092a0e02804267257a01422010628147001061b9450050a8f418a0e4080418bf507044c4ea03a96832111e831400050a804068050a8302445541814221a0628384c010601d504050886818a0e0884018f35
  | 5, 2, 7 => 0x7a844020c03a84426120385d504050880426a1c028443a0c507311480106283816150802941c054f030c0a051b8302417507045101303aa7d02010605d45015008300ea0e4f0a418075070d0020a10a83816371e82941c0535004a2a1c02a38200c5
  | 5, 2, 8 => 0x58e0020a0ba83822a10601d41c401c00418a0e1b8302407502854f40109a8380a9e060ad42a100601c2ea0542104020c507014220c7b281422510905d5ca050880426a0e1c990200c53c80418070ba8380a7906049506050880426a0e0083144075
  | 5, 2, 9 => 0x4d0642210062814700c0905d41c050889026a0e0280418fa57c854020c03a81566110e83141c057c00418a0e7b804180750e83078070ba8380a4f0084d450050084c78a0e028cc520c50702c703d052838169e0082940a150eac018a0e028455a0c5
  | 5, 2, 10 => 0x70e03610062838c8010981d41c057d80418a0e08874060750284418122c283816110518d462050883024a0e02928020c50a8043e1303a81420131e05d41c050604914a5b0084c0e17507014b61309282c220105161446050a80426a3105844020a5
  | 5, 2, 11 => 0x59d02201052814220107965438057f80418a05198041817507040263c03a8642a0c0901d462057f00418a0501044200c51d0142a0101a814e811060ad41c1100831faa050100418135708142a010628380a15313a95f8190880418a0e1c03024075
  | 5, 2, 12 => 0x2808020c13a83a0411008315460b0880414a2302a2c021350296c020c2c28142a130905d41c054723424a050a8401845514014223d09a8700a110d04d41cba008300ea3a088042653502854200c21a81602010605d41c01099240ea058005402135
  | 5, 2, 13 => 0x2d06466010628380a117704d41c11008320ea0e08c182607507054261203ac140a020083141c0b1a00414a0e08c10180750740c22ad0628389e010181d450110084c0ea0e28004180750284402140ba83866010601d41c05088bc06aa7028e0020c5
  | 5, 2, 14 => 0x7014f2100628142a1d0607d41cc4008300ea110804c0e175070e422100628380a340604941d090887418a0e08804280750c844200c842814322600831474050a83024a0b02854024350296c3a0c0ba90168110083140a37080302ea0e02a2cc4ea5
  | 5, 2, 15 => 0x716c3a0c03a838230c0601d41c0508b2c18a0e028dc540c507044141210a8386e100601d450051c00418a0e029903a0c502ad0020c5fa83822014a01d40002008300e80508840a21750742c22100628380b0a0083141c05089fc26a0e0604954075
  | 5, 3, 0 => 0x28e0200c0ba83a12116503143805089fc18a0e02b24020c507014223d09a81404010602941c4f060480ea0e4f804190e50706c020c5fa83822011382141c111504c0ea0508804261750284418122fa8646601062a540025088041880e86844200c5
  | 5, 3, 1 => 0x2844200c2c2a7d68010601d40a0c158f02ea3102844200c507044021303a838bc010601d41c01018f00ea9f0d804181750702cce010528380a100622941c0508c421ea0e028980213507014b61009a82c321100c2141c112b0300ea0e02970183c5
  | 5, 3, 2 => 0x702c7a0a1e2c4c0a110083141c054403078a7702844b81f50702ce2010528380a670604941601050f02eb1208804184550701622010628a0223d06029450050887418a0e1c0401807507014220128a8a00a01061c943805088f418a2802b347a0c5
  | 5, 3, 3 => 0x7a814220109ac500a11060ad41c0508b5818a0e028e0020c5028e0040106283816111384941c053883024a0e060ac7807502854025122a8000a110083d050cd008300ea190a840180750a87418070ba82c501105049450050a80426a0e02a7852135
  | 5, 3, 4 => 0x70146e1309285402360601d4ec11008303ea1558004180750727d020109a8142a100985d41c05470411aa0508970181750701422ea8b283822010502141c11290486aa053c8042617507044026d03a8392201480f140b150880426a0e0280426a25
  | 5, 3, 5 => 0x20044020c0babe40a150084d41c118d0300ea0e02c64020c5070144401062838221d06461422010181c2eab3088041807507014220309283a12115203140a01061f82ea190880426a95070162e010628380ad30083140a2e0103014a0e0284542135
  | 5, 3, 6 => 0x58447a0a0ba8e80a1508031446050880640a0e02804191f502845100c0ba8142a01064794f60e02a1018a9f0e204020c58e8142a010628381611050ad41c150804c0ea0e8e044020c50702c0a04062838225c0601d40a11060490ea0e8d815500c5
  | 5, 3, 7 => 0x7014232209aa1422010601d41c059080418a0e0803154075028447a0c6da844182b0385d41c1d098f00ea5a0c844b80c507014221d0629dc221f0901d450115200418ae402844021f5071a8020c03a8380a340803141c0500830e4a0e00830fc075
  | 5, 3, 8 => 0x7101422b0062844020c03b6d474054f00418a0e028b8700c59181422010628146e010616140a2e1c00818a31028dc020c507045100c03a81592010616141c110802842a0e4f004260754884402900ba9dc1c050203141c051c04c24a0e08840190e5
  | 5, 3, 9 => 0x2ca004010528380aba0084d41c110649c0eae502844020c5070164c01062ac450110082941c051b830c6a0e08804192550713c200c03aa0c0a110083140005020303e81b088401817518844021303a8393e010649140a190a84c24a0508840185f5
  | 5, 3, 10 => 0x701422440628380a1100ca9446053200426a0e0299c200c50701422240628443a130385d45005088a418a050a8f4181f5074a422ad0628380a330084d41c114b1840ea0e0596c020a50296c7a0c0ba8380a040606141c052d83056a0508804a2585
  | 5, 3, 11 => 0x704420521aa8380a13092a941c056200426a0e0584420275070142a5c0628380a710803140a02008311aa0e1b8741807507016580c15a8380a110eb394e8110084c0ea0b14044200a5058142a1f0928380a641e831446050a80418a0e02844192b5
  | 5, 3, 12 => 0x2c002a0106283868010981d41615008282ea0e028465c135029d070010628380a110800d4aa11008300ea0e028a8183c51d054021303a8380b2d0083140a15060ac2ea0e02a783a0c5070146e1009a8a00a113f83141c150080c0ea000280802134
  | 5, 3, 13 => 0x3b844201f03a8380a5e0084d41c910a80520a2302a2c020c5118142a130928382a0c1581d41c380e8300ea05088401887507044192f03a814221f091654388e008300ea0e4f86c340c50702c2a3d0528386e010508541c050aa2018a0e0083092075
  | 5, 3, 14 => 0x70e0020a10a8a00acd0084d40a740887418a0e4f86c0213507044020c04281432150804d40abe008302ea0e02804193251c844200c0fa8380a110082141c11830300ea0e02846620c507016600109a8380a380804d53e055a00426a190a87418075
  | 5, 3, 15 => 0x84c78070ba8e80a150e83141c11150300ea28028dc181254f87036010628382a1d0981d41c0b1b8044ea9802844021f507014220176282c50370082941c0500ccc18a0e3b304020c502844184e0ba814222a0605d41c05098ac78a0e02a78480c5
  | 5, 4, 0 => 0x1044020c03a9dc0a110083d41c051300418a0e02ab8020c5058142a100faa7c0a740604940a260100418a0e02844b81350707418aa03a8380a01063bd41c370803014a0e1c844520c5058e422010fa814e8730084d432111483210a0e088309c075
  | 5, 4, 1 => 0x702c0401052ad0221d0601d41c400880426a0e058e0022750713c3a0c03a88c0a116384941c059b80418a0e0284026aa50a804184303a81422131585d40a11008326ca0e029a802135058a07001052cd40a110083141c050883268a0e02804267e5
  | 5, 4, 2 => 0x7014080c1628380a020604941c11098ac0ea050083078585028dc7a0c0ba8382210064e9462050083078a0e028a4188a59c8142201062814220109b6d41c050083270a0e02950263c5029d0020c46a8380a37060ad41c0508a2026a15008300e455
  | 5, 4, 3 => 0x2874183c0ba83836110804d41c050883276a0e1b8f41807508804180737a8642a100602946e010601c2ea2302854201350701418631e28380a1109c9d41c39088f418a05010301412507044020005281422100f965546115200418a0e089ac18075
  | 5, 4, 4 => 0x2854020303a8380a9e1e83141c0b1c00414a9b02854021352d064221309282c70020082941c110e9486aa7b089e8180750704402ce03a8380a1515031422012881c2ea0e028e0182b5070142251092815a4010605d42a010f81c6aa0e3c80418075
  | 5, 4, 5 => 0x716c021303a814223d0616141c0b08a5c14a38008300e17507014700c0928c40a111e83150605089a418a051c00818125058642a010528380a110e80d42a010600c0ea0e0e830780750e044181203a81422540985d40a190a83056a1c02a38340c5
  | 5, 4, 6 => 0x9f8142a010629dc221d0f81d40a6a060482ea0e02804264950880418072c28380a01064f940a74089fc18a31088041807502954220109acf40a150083141c112a04c0ea0e02844033c5140146e10062814220c3185d41c01062280ea2802844340c5
  | 5, 4, 7 => 0xa1814220109a8380a010650941c110618c0ea05470051a175070142a1315a83822010650541c0b0887414a0e02810180754f814e8100628381601051c941c01050f042a1c02a38021350285418121828380a220604941d401c00418a0e6a87418075
  | 5, 4, 8 => 0x7238028d03a8380a118304d41d450884014a0e0283056aa507014230406288c0a640083144605088418eab10c844030850887418070ba81612113d03141c052780406a0e02c04020c507014181239286423440083140a74088f418a0e028cc020c5
  | 5, 4, 9 => 0x9481404010628380a671483141c050880528aa308804180750e015020106281404100602941c051a0f418a83028441812541014220c0928380a020803140a34008302ea0e028440214507014c85c0628381601052a95040b0880414a150084c0e175
  | 5, 4, 10 => 0x38a8008300ea0b5a044020a507014b61d0628380a118603141c11700300ea1100828421754d014040106282c5001050f154e0500830fca0e028468c0c5
  | 6, 0, 0 => 0x729422010601d81c0b02844fe0c607014221009a4181c050a80419086070153c01062a581c110e830140760003822100981d4f6050880418306a383822100601d80a8e0880426176588380a1100c2181c0508804191863b8380a11148318ee0b02844021f60701422011b0318003a0a80418075
  | 6, 0, 1 => 0x701402131e01d8160508804181760701422100504d81c0508d28021360723822010981d80a15311e8020c6a48700a110083181c0508804274862d01432110803181c110084d8e0761d0380a150083181c053100418aa6070142a01060859c40e088041807607014701b0083180a010604c78176
  | 6, 0, 2 => 0xa68380a9e008318b40e0887418076000380a380803141c0508a2018356070142a010645981c010604c780764d0380a110084d8f60e02978020c607248221d0601d81d4c02844020c6070142201050d58009f02ad0020c507014220106201a960e02844020c6000380a110084d4000e02978020c5
  | 6, 0, 3 => 0x54044020c0385daa00e0880418076070151c380083181c11060480e5363b8380a111e831a9e8202844020c60e4a40a11008318000e02830563c507014234e008318ee23028440213607014d4010611580a810880418176000393e1b00831400050c854200c50702c22010601d81c0b54044020a6
  | 6, 0, 4 => 0x3b83822010601d8460e02844200c6000382a1d0601d41d5105844020a6070441812038d580a110084c2e306058a00a150083181c9102844020c602a38e8110803181c050884018cc62d02c32110083181c0508830262b607014c8010616581c11008300e936000381601050f14b40e0284420136
  | 6, 0, 5 => 0x2d0380a29060f18f62302844020c6070153a110083181c11080303e0760704420520601da8e0e02844261260284402130385d81c051c844020c6a90380a113283181c19088042607600004183c0385d40a11060482e4560286422010642181c8108804180760702c22010504d81c050e804183c6
  | 6, 0, 6 => 0x2804180a1e05d9360e02844020c6070161a11008318460e02804263c60284402510605d8f611008303e07607014220109af581c051b804180760704402990601d81c0b028dc18126588380a11080318000e02854201354c03822010601d822010604c0e1760742c0a110083181c0b14044020a6
  | 6, 0, 7 => 0x14220c1585d41c0565004183c63b8380a010628980077028443e125075000a110084d81c0b028447a1f6070142201290318000e029a8020c5070151c110e8318000e08804060750702c22010509d8b40e02844ca0c6070a00a110604981d4f0d844020c6000380a01061f941c0538804180a6
  | 6, 0, 8 => 0x7004180a1e01d8000e058447a0a50702c22010f81d81c0b08804a4076070452e010601d8000e02845100c50701422018404d81c05088304e126000380a9e0084d4000b088041417507016a611008318000e20044020c5002140a110083141c050c8e0020c6000380a10062a941d0302844020c6
  | 6, 0, 9 => 0x2aa168110084d8b405088a418176072440a110087d8000e4884402905000380a110649d41c051c00418076070151c730084d8ee0508988021f60701422540604d8000e088305607507014221a062fd8740e02844021360701422010988580a110e8041817607014b6010604d81c910284426126
  | 6, 0, 10 => 0x701432110e8318ee0e029900213607014220c4804981c110eac0180760003836110803141c05088f4181760701422970601d81c0508830142b607014220c15b61846050880426176028642a010601daaa0e02844181264f814221a0605d81c9f02a3818126aa0380a1100831a9a0e0295c020c6
  | 6, 0, 11 => 0x94814b6010605d800053a044021350016832110604941c9f088681807607044020c03ae581c050880426bf6072440a112a04d8b40e02844186062d03822290601d80b0908804181f6075580a110083180a11650041817607014221f0984980aff3a044020c60701470010504d8b40e0083078076
  | 6, 0, 12 => 0xa3838221d0601d9620e028dc020c60704594010601d81c050887418076058a00a110084d81d580880418076948142a010607d81c05088041859607044200c0394d81cb8028440213608804180a0385d80a150083026176070151c010623581c05ab844020c61183822010981d81c0552004183c6
  | 6, 0, 13 => 0x2d03816110082981c11080300e3560e0142201062fd8000e2d80418075070142a010981d81c0b02a2c020c61d044020c0f81daa40e0284418126ac8380a1100ba98b40e02844182b6074a40a640083181d1b02844020c64f81422010985d81d4f02844fe0c600038221d0981d41d1202844020c6
  | 6, 0, 14 => 0x702c0a110d03181c9f088042607607014020c5501d81c0b1c044020a607014221d0618581d4f028447a0c61d03822010181da8e0e02844201360702c0ac40083192411008300e17607015241106049a9e05088041817602844200c0b91581d4008804180a607054020c0981d8b41908988020c6
  | 6, 0, 15 => 0x70151c111483181c2802844200c60706422a40083181d4f088041807607044020c0508581c051c044181260727c0a92008318000e02854182b50701422010508581c0508804183560702c0a370803181c052d804180a62d044020c0385d8001c02a38020c50701422010643981ca50284402136
  | 6, 1, 0 => 0x54020c0385d41c9f028e0020c60701422100609d81d5c02844020c6070142a1d00831a522802844020c602ad022010601d93e1c08804180763b8380a110d03181c0527804180760286c22010605d81d5b02844020c6001dc0a110807d4000e05854020a50701422010656980a115200418176
  | 6, 1, 1 => 0x2aa022010985d81c110e94818076118380a150084d81c0547044fe0c61d038220c0901d81c1b08804180760751422010601d8b40e02854520c60702c0a110084d81c1152004180760701422690083181c9102844201360880418070baa581c05ae844020c63b8142201060c181c050883024a96
  | 6, 1, 2 => 0x1402131e05d4000e02844540c5058a022010602981c0540844021360e02c0a11008318ee0e0284402136058a00acd00831aaa0e02844200c6070142aca008318162802844020a611814220109b1d81c9f02a38200c602854020c0505d81c0519844020c6070443a0c0f81d81c0508806bc0c6
  | 6, 1, 3 => 0x7044020c6381d81c05088043e3562d01422010611581c9f028443a0c6ac81422010607d81c0508804a43561d044020c0394d81c0b088041827607054020c0501d81ca808804260760701422100f84d81c0508d7c020c6070151c111e8318000e02844184e50702c0a110089d81c050884018906
  | 6, 1, 4 => 0x7014e611098498000e0084c78075070146e010604d81c0508a58020c62d0380a9e0604981d51028dc020c60702c0a0c090f181c0508d28020c6070142262b084d9ca050880418d063d81422010f84d81c1100948183560016832110803141c0508804194860702d22110084d81c050880419606
  | 6, 1, 5 => 0x2d01432111483181c0508a5c0213607014220106589800050a804184550702c0a1100a4180ab40880418d06070155038008319069f02844020c60702c0a112e031aa40e02844200c60284402510b91581c0508804180364d0380a110083181c05088a418076070140213480f18460e0294002136
  | 6, 1, 6 => 0x701432111e831aca0e02844020c61401422010608581c050880419246000380a11098ad41c0508806c80c61181432110084da8e0e02844182b63d8380aff088318ee05088043e076070152411080318ee2302844020c60701422010658d81c0500828263c62d0382a010601d8ee0e02830243c6
  | 6, 1, 7 => 0x702c0a1100d99816050880418db60701470110803181c0b08804180a60701470010604d80a3908804181f60704402270981d81c05088311a126a383816110082981c0b02844020a607014bc110083181c050aa90020c60701588620083181c0508d84191663b8380a112e0318ee11008303e076
  | 6, 1, 8 => 0x2d0380a01098f181d6908804180760284402134805d81c053b044020c6ac838ec110083180a190a804181360004402130385d40a11008300e176070142201065a180a11008302f1e605814220c0905d80a11b380418176000380a371e83141c050887402136070142201063698000508804186f5
  | 6, 1, 9 => 0x118380a01060f18000e1b80418075070142201062f581d6c02844020c607014236b0084d81c050884018a9607044020c038c18b40e0284452136070142201065a98000508804a21750701550110e83181c9f02bfc020c60701422970604d8000e029e4020c507014223d0601d81c110e8300e536
  | 6, 1, 10 => 0x7016c201098f181c110084d20076000380a1d060f14001c028441812507014222a0608581c0129030780761d03822100601dada0e02844020c60701404010602980a1100828261763b814220c0905d81c0b08830240760701470010609d81c110e8300e3560727c0a110d04d81c8108804180a6
  | 6, 1, 11 => 0x701550730084d80a11008303ea662d06422010601d81c0508ab4020c6074a40a9e0083181c050880419086000380a5b0084d4f60e4f815500c607014221d0604d816052d80418176828380a380083181c051b804180a6588380a01060f1800051c004181750753c0a110d03181c0508b2802136
  | 6, 1, 12 => 0x7016dc110083181c1100830c2076029e4020c0b8c18740e02844020c6073840a110084d81c050880418216000380a112a04d41c1100828260763b838220c0901d816050a804181f6073900a11008318000e02804188a54f8700a110d0319620e02844520c6072440a11060499ca0554044020c6
  | 6, 1, 13 => 0xb80380a11008319b20e02844182b62d01422010985d81d4002844d60c60727c0a111483181c0508dbc020c6070142201061f98000e1c0041807507014220c0f8ad81c05471cc020c60701472110604981c0508c40182b60e0142262008318000508804185850702c0a64008318003102844020c5
  | 6, 1, 14 => 0x701470020083181d4f028440213607014e6110804d8b40e02a78200c6000642a010601d446050880418176b90380a110084d81c0b02840183c607044f4010601d8000e028441863502844020c6605d81c0b088043e0a6589dc0a110087d81c050083026aa607016e211008318f60e02988183c6
  | 6, 1, 15 => 0x2846c2010985d8b40e088042607602844020c6805d93e1c02844021360701550010623580005088741817508804a40c0385d81c051c004180a60701422970649d81c0508948181260701423740083180a3801004180a60704403730601d8000e08a5c180750724822010981d81c0508804193a6
  | 6, 2, 0 => 0x94814e811008318460e08804180763b8380a10060f180a190a804180a6072442201060859620508804181760727c0a113f831800050a8042617502ad022010604d80a11008303e5962d0e80a11008318000e02a38028d5471d022010601d81c110083198076072440a112a03181c0508806ea0c6
  | 6, 2, 1 => 0x7046c2010981daee0e088041807607044020c6801d81c114b0741807600038221d0601d41d5108a90020c6058a00a110083181c050d84402136070443a0c1581d81c050880419766075140a110084d846050a804181360701422a40084d9620e028447a0c6a78700a110083181c0508a5c180a6
  | 6, 2, 2 => 0x70142201290858001c02aa0020c53d81422620605d81c050a804269062d0380a380083181c4008988020c65883822010601d8000e0a804260750701422e80084d81c0b028440378651ca40a110083181c9f028447a0c60701422100623581c0b02854181263d838221d0601d81d290887418076
  | 6, 2, 3 => 0x70142a010504d8ee0e0285418126710380a11008318000e0083154075070142201065e99625a0c844020c6070142201065e581c054f004190860701422010621981c0508874180a6000380a34008316b20e02b04020c60581422100605d874050880418a960701422010f8858003a02854020c5
  | 6, 2, 4 => 0x380a29060f141c05be84402136000700a11080314000508804185f5418380a11008318ee0508840181760702c0a111503181c0b08840180760704418120385d800052d83024175be0380a110084d8f60e0898818076074a40a57008318000e088041421507016f6110083181c01060f00e356
  | 6, 2, 5 => 0x701516010601d81c9102844200c6070142201065f98b40e028443a0c60701422290604d8000e0299018125002d022010601d4000e278041807507014220c0916581c050083014aa6075440a01060f19ca0e02844020c60701524110e831800050a8303e1251881422010608581c0b02844028d6
  | 6, 2, 6 => 0x701422010624d8ee05088043e136118380a1500831aa00e02844020c602854c4010607d80ab408804180a60701472110803181c050883024536c08380a11008318b40e02854021360296cc4010605d8ee0e08840180760701700110083181c0508804197f60702c0a110083181c9f4706c020c6
  | 6, 2, 7 => 0x702c22010510d81c050880419836070142b610084d8000b14044020a5000380a150e831422010601c6a17607014220c090d581c150094818076072440a01098f1846050880418c760701423820083180ab40880419666075140a110082981c0532188020c607014221a0601d81c05008304e3c6
  | 6, 2, 8 => 0x382201290d540a11008302617607016121131031aa2050880418176000a00a11060494740e08874180764d0380a710083180005088a418175000380a3d060f140a5508988020c694814020c1e05d81c0508840a40c60003816110089d5620e02854020c6000380a113483141c053980418cc6
  | 6, 2, 9 => 0x7014020c480f18460e02940020c60880418070b91581c05398441812607014220c0911581c0b028dc7a0c62d0380a111203181c050898ac20c6000380a370084d5340508804181f607014223d0604d816051b80418176070142201098c181c0508830861264c0380a110083181c0b48844020c6
  | 6, 2, 10 => 0x70142201066118000e0284418605071011c110083181d510880418076428151c110083181c28028447a0c63d8380a15310318000e088a4180753d838020c1e01da8e0e08804260760701468010608581d2900830780760702c72110083181c0508804260760702c0a11098498000e0284402035
  | 6, 2, 11 => 0x70a022010601d81c051c004188d60701422010661d922050880426176001683211148314b4050c844021360701422010661981c0b02844025260701422012883180a11008304e1760702c6e010601d800050880418875070170a11008318500508988020c60702c0a150803181c110083026076
  | 6, 2, 12 => 0x3b8380a15080318740e2780418076000380a84008317120e02844020c607014220109c81846050c844020c6070142224062a580077088043e075070151c01062fd80a8e0883024176070142229060298b41908804181360e01422010601d8ee0e02844261260701710110084d81c9f54204020c6
  | 6, 2, 13 => 0x7044200c0385d93e0547004181760724422010981d800052d840181753d8381611008299340e05844020a6070158c110083181d2905844020a6a90380a111483181c11008304e0760003816110082941c1100833140760702c0a9e0083180005088f418175000380a380084d68e0e028e0020c6
  | 6, 2, 14 => 0x2844020c4805d81c050884018596a78a00a110083181c0508875600c600044020c0385d416050880418586000380a114b84d400050a840181f50701418121e01d8620b02844020c607238220c0901d81c8e0d844200c63b81422010f829800050c8540213507014227a0084d81d8b02844020c6
  | 6, 2, 15 => 0x71038221d0601d81c9f4700418076070142201062e580a8e3a044021360702c0a110618d81cf908804180763d838ec110083181c1144004180763d8380a8b3103181c0508804198c600038223d0601d4000e02990200c53d844020c0385d9340e028441812600038ec110083165211008300e176
  | 6, 3, 0 => 0x7044021f0981da8e0e028443a0c60704402520981d81c05088f4180a607016c201060f181c15008300e35607016b0110083181c0508804198d607044020c4801d81c0508840185363d8380a010627180a110083014176000380a01062714460e0284402136070161201060f1aaa0e0880418076
  | 6, 3, 1 => 0x74a40a5b008318000e02854520c5588380a110084d81c05541cc020c60002c0a150087d41c05088401835605814e8110083181c0513004180a60702c0a11050498740508804181f607014020c1e2a581d8f02844020c602844020cb305d81c050880426d06070142201066398000e028443a135
  | 6, 3, 2 => 0x284418120385d81d4f02844028d60701422240083181c0b088741807607064220c0901d8740e028440203607044020a09a4180a9208804181761d038020c1e01d81ce102844020c607044020c0501d81c0b0883014126075440a150083181c05088a418a960284418120b8c181c0508a2018076
  | 6, 3, 3 => 0x284724010605d81c05089a418bf6000001c05020310b40e028447a0c62d06422010602981c051c004181f60701422100610d81c05c8844020c6a903822010601d81c0b0284402ea60701600110084d8000e0280426aa55182c0a11008318002802844200c507044020cb301d81c050880419906
  | 6, 3, 4 => 0x75000a11060498ee0e0887418076070142a010609d934050880418436a68380a01060f18000e028455a0c502c2422010605d81c0b02844201360702c0a340083180aff5a044020c60701422130905d80a38088041817607014e6110803181c050884018456b90380a11008318f60e02844c4136
  | 6, 3, 5 => 0x701422a1060298002302854021350296c020c0385d8000e02a781812507014a0010604d81c0b08804142160702c2201060d581d03028452e0c60001568110084d40005088043e59502846c2010605d8ee0e0284402ea62d03822010601d80a110084c2e5960764c22010601d81c910285402136
  | 6, 3, 6 => 0x7014220c0908581c05458041813602854020c0f81d8b40e02a78520c64281422010633180a8e088401817607014020cbc0f18ee0e02844201360742422010601d8f60508988f40c6000380a151e83141c380880418076070142201ca03181c050883210126948142a010605d80a11008302ea96
  | 6, 3, 7 => 0x74a42a010601d81c11008300ef3607044020c03aa581c050a80418906075440ac40083181c05cb044020c607014221d0607d81c05ca844182b607014221d290318f60e028441916607014c8010601d81c11b080418076588380a112e03187411008300e1761d0380a110604981c0b0284402436
  | 6, 3, 8 => 0x70173611008318b4190880418a963b8380a640604981c0508804199a6a681422010605d9340e02844200c60704402130394d80a11008302e58607014200c1e01d81c8e0884018076cc8380a110083181c05088041998607014221a0604db2e0e02844021363d8382a010601d81c054f188020c6
  | 6, 3, 9 => 0x29cc22010985d80a110084c2e45607016fa110083181c0508804199c605814020c1e05d81c0508830570f6ac8380a01060f1800053a0441812507014220c092fd81c110084c0e356be0380a110083193e05542d0020c61d01422010614d81c0b0299c020c607014700c0504981c118300418076
  | 6, 3, 10 => 0x27c0a740083141c0511004185960702c0a110802981c051a044020c64f814220c0905d81c055d004180a6075440a110084d850050880418076058a00a11060498000e02844521353d8380a01098f19f80e02844020c60702c0a3d060f1a9a0e0880418076074a40a01098f180a1100832f0176
  | 6, 3, 11 => 0x29d022620083181c910284402c762d0393c010601d81c0508a5c18ea60702c020c1e01d81c0b08840180a6a69683211008318000e45804180750752502110083180a11080302e3060701422620629981c0508c1818076070142a0c0901d81c0b028dc02136076740a1100831800050886818175
  | 6, 3, 12 => 0x727c220c0901d8380508804181360008c0a1100b1d41c0508804279f6076780a110083181c0508804a24560003872110803141c9f02a38340c602844200c0385d81c190884018076070443a0c0385dab27702844021f607044020cbc01d81c2802844021363d83916010601d81c730880426076
  | 6, 3, 13 => 0x701422100985d81c050ad84020c63b838020c1e01d80aff0880418176070142213638499460508988020c602844020c4685d81c050880418dd6072440a01060f181c05088044e1360701516010602981c05d0044020c600038221a0601d41c11310741807607560221d0601d81c0584854020c6
  | 6, 3, 14 => 0x7014221d0614d80a11008302e80607016d21100831800050880426175070142a01062a581d4002844200c6070147201060f1ab205088041817607044020c03c6181c0b02844182b6070151c110984981c11008d818076588380a640083181da102844020c60704560010601d81c051c00418436
  | 6, 3, 15 => 0x701422100642181cf90284402136a7814e8110083181cff08804180761d0382a010601d8000e02a78200c507044020c4681d8b40e028cc020c6000380a111e84d4000501004180a53d81422010985d81c050604c243c607014221a06029a8e0e028447a0c605814223d0605da52050880426176
  | 6, 4, 0 => 0x1d0380a110803181c05088401821605844020c0385d81c0508804180763b8380a11060adab20e08804180760701422010647981c0508d9c020c6a90380a110d03181c050887418356aa8380a110084d81c050887419a268e8380a110083181d29028dc020c60727c0a8e0084d81c4054044020c6
  | 6, 4, 1 => 0x70155001062fd81c11440300e3563d8380a81088318000e0284402515070142262063a98ee0e05844020a63d83822010981d8ee051c844021f60702c223d0601d81c11008280e356074a422010981d81c0508804269060701423a30083180a6a008302e4560003822010981d41c0500948183c6
  | 6, 4, 2 => 0x701423a50083181c0508804186163b844020c0385d81c050880414136070171011008319622802844020c6029d03611008318b40e02844340c63d83950110601d9220508804181760016832110084d53e1c02a38020c6070146601062a5a9a0e02854020c607016128b0083181c050880419a46
  | 6, 4, 3 => 0x702c6e01060298000e028e0020c5070142201b304d800051c008020c50701470100602980a3908804181760702c0a1100c218ee0e02990200c60701432110984993e0554004181760702c0a37008298000506048781753b838ec110083181c050083078a66070142201064818001c0880418075
  | 6, 4, 4 => 0x7014f201060c18380508804180a607074020c1e01d81c91088042690600014e8110803141c9108804180760727c0a810083181c050884018bf607044020c13a418f60e028e0020c64d0380a380083180a110604c24176070142a01065e181d29028e0020c6a90380a110084d81c0b0296c020c6
  | 6, 4, 5 => 0x380a220083140a6200830781760284402520605d81c050880427a7600014d4010605d4ee0e0284403086070e422010601d8162802844200c60701422010669981c050884c24076074a40a114b83181c9f54004180760003818121e01d41c0549044021369481432150083180a190880418a96
  | 6, 4, 6 => 0x296c020c0985d81c05848440213607014180a090f181c0b028443e1260701470110084d81c0b028e0020a6a68380a8b008318460e02844020c60701508110083181c050a8401807607014223d0607d81c110604c24076076a00a1100831800050a804183054f81422100605d8b40e0284402136
  | 6, 4, 7 => 0x701612a80883181c9f02844184e602854020c0f84d81d29028443a0c60727c22100601daee0e02844020c60701422960e8318000e028443a0c5070143a0c1e01d81c6200830780760702c70010602981c11009481807607238221d0601d8000e028041872507014020c1e16581c0508874182b6
  | 6, 4, 8 => 0x3822880601d41c0500831d43c60702c0a151e83181d290285402136d50380a110083181c051b8041821607014220109aa581c05320041813607014221009b1d9620e02844020c6070142201d48318000e0584414125070153c010601d816050a80418176ac8380a15008318f60e028443a0c6
  | 6, 4, 9 => 0x20c0a110083141c0b0880414176070142201066ad8ee05088043e5960004418120385d41c11008300ea66a48156811008318740e08804260760704402130388590a0e02844020c608874020c0385d81c110083014906070151c110804d81c05088305617607014020c051f98f60e0285402136
  | 6, 4, 10 => 0x70142201066b18460e02844261262d0380a112e03180a8e08804185f63d8380a116503181c0b08b28020a60702c22620082981c050083078356003940a110083141c050083079a260701508620083181d290280418aa60702c2a010601d8b40e02830243c60701600110083181c0508030263c6
  | 6, 4, 11 => 0x8c0a1500831450050880418136070142201066b5aa22802844020c6071d82262008318000e02844480c58901422010605d8ee0e0a80418076028443a0c0385d82262008300e176000380a500084d41c19088741807602844020c0b96581c9102854020c6a68380a110084d80a110602824176
  | 6, 4, 12 => 0x2d0380a9e0084d80a1100831d41760702c0a01098f181628028dc020c6588387211008318000e02a2c02135070147001061f981c05008304e496029d022010601d81c0508a5d5a0c60701422010635d8005b008300e1750701472150083181c050880419ae6ac8380a8b008318000e0296c18125
  | 6, 4, 13 => 0x2844200c0985d81c9f02844261260753c1611008298000e320041807507044020c0396581c054900418bf60701432110804d80015008303e07500014200c1e05d41c0508806f013607014221a0623581c1106028240763d8380a8b0084d81d51028440378607044020c03ebd81c050a83026126
  | 6, 4, 14 => 0x7248220c0901d81d4f028441812600038200c1e01d40a15008303e0a61d0142a010601d81c1100831d40763b8380a01098f181d0908804180a607014b66200831b2e0e02844020c602844020c1a85d80a110083344176070142a012903180a5b0083014176000380a110d04d4b4050883024176
  | 6, 4, 15 => 0x7044020c038d581c05088051a136000a00a111e8314001c02844340c52d038220c0901d8003a08804185353d8380a115203181c1108030260764f8700a110604981db002844020c6070443a0c3081d8740e028443a0c607014c8010602981c0542290020c6588380a9e0083181c050884026076
  | 6, 5, 0 => 0xd903822010601d81c050d844181264d0380a01060f181c050083014496075140a11060498ee0e1c844200c60581422010985dab20e02844021360701762110083180a73088041817607014200c050f181c0b02844201f60727d24010601d800050a83024175070142a010629981c057f84402136
  | 6, 5, 1 => 0x3d8380aa80884d8000e02845dc0c50003823060601d4000e0a830240750e01422010623581c1100830860760003816110802941c150e80418076029d02201063318f60b02844021f60701422010604d81ce302844020c6075300a110084d81c0b028447a136000a022010601d4b40e84844020c6
  | 6, 5, 2 => 0x3bca40a110087d80011080300e1751401422010602980aa808804186f6ac814227a0083181c0508d3802136000700a110084d41c0547044182b63b81422010985d81c05d9844020c60702c22010981da920508804181760727c0a1b0083181c73088041807607044020c0391580a153100418176
  | 6, 5, 3 => 0x752422010601d81c050a8741807607054c4010601d81c9102844021360702c020c050f181c050880419b46070142a010616581c05088318e1260701422010609d81c050a830141260701422010662981c0b02804143c60702d1c11008298740e0293c020c62d0380a10060f181c0508804199f6
  | 6, 5, 4 => 0x701582620083181db502844020c60702c0a380083181c051c84402136828380a110083181c9f02aa002136000380a13090f140a01060f00e17602844200c0505d91c11008300e176418142201062fd81c1908840180a60727c0a8e00a358ee0e0880426076070151601062998460e0284420136
  | 6, 5, 5 => 0x2d0380a150604981c1108030140760702c0a114b83181c050a84018136058143215008318000e02898020c5710380a110e8318000e0296c200c507044021f038d581c9f0887418076070440252038d581c050880427b66070142288008318f6230284402136070142a01063a9934050880418176
  | 6, 5, 6 => 0x70143211060ad81c050a80418356070142201066e5a92f502844020c6070142201066e193e1c02aa0020c6070142a010668981cff20044020c60701422010624181c050880406076000380a11313a941c050880419b76a683a12110083181c114b004180760003822010601d5360e0284402136
  | 6, 5, 7 => 0x7014020c840f181605088041417607015fe1100d9981c0b0c844020a62d01422100605d8ee05088303e1260701480110083181c1100830060760727c0a110804d8f60e02844c4ea64d03822010601d81c050880418bb607014c401098f18ee0e028e0020c60701422012904d81c050880419276
  | 6, 5, 8 => 0x2844020c0bb6981c9208840180760702c0a01061c98740e02804183c607014020c1e08581d4f02844200c6070153c010604d8161100830141760701422010602981ca502844c40c60701422290642181c0b028447a0a6028082201060298b5290c844020c6076e80a110084d8000e02a78520c5
  | 6, 5, 9 => 0x2d03822100601d8000e0280418a25070142201066f593e1c02844200c60701778110083180a1500830144360001422130905d41c050880426a66dd8380a110083181c052f00418a669e8380a11008318ee0e02888020c60003816370082941c0508830560760702c223d0602981c0b028443a0c6
  | 6, 5, 10 => 0x72442201062418000e028dc1812507014020c8b0f181c055404418a66000393e8100831422010601c2e306000142a100605d41c050883024306070142201066f981c054580418ea69f8380a110083181c0b0880414076072440a1100a41800053c804181750702c0a150084d9eb2902844020c6
  | 6, 5, 11 => 0x2844c4010985d81c05c9844020c6072440a110082981c050884d201260702c0a01062a98000e0884c24075a3838220c0901d81c050880419a764102c0a11008319620e0299c020c6070143611080318ee0e028443a0c6075140a110803181c110e804260760727c0a1132831800190880418a95
  | 6, 5, 12 => 0x70158c38008318162802804183c607014220a098498000e058e0020a50704402130385d81c051b988020c602844020c8405d8b4050c8441812600014b6010985d40a3801044020c607014239200831a52f902854020c6000382a100601d41ca80887418076070142201066fd8ee0e0285402136
  | 6, 5, 13 => 0x380a380604941c050a840180a6000380a640084d41c9f02844d20c607014223d0608581c05088742607607044c4010981dab20e02990020c60581568110083181c050880426596000383a0c1e01d47405088041817602844020c1085d800050a8043e1350750022010601d80a740880418136
  | 6, 5, 14 => 0x1432150604941c0b0d844020c602844020c8b05d81c0508805d41360702c22a40083181c0511044020c6a8a8c0a11008319340e02854020c607044020c8401d80aff2a844020c6070142201063cd81c110e83026076070142201062a581c052d80418076000393c010601d41c050884018c76
  | 6, 5, 15 => 0x542d022010601d81c051c188020c62d0387211008318b40e0284426126070153c01060298b4190880419086028e0020c0505d8f60508988181f602ad102110083181c051c004181760701422010994da9af902844020c61d03822010601d81c11008300e216000380a10098f141c1100948180a6
  | 6, 6, 0 => 0x380a330083141c0b02854020a6070142201061618b40e02854200c6118380a110604981c11008322c0763d8380a11063418620e02844020c64f81422010621d80a11008317e17602844020c228c180a8e3a0441812607014220c0933181c05088042635607014220109e8981c051c328020c6
  | 6, 6, 1 => 0x3b81422100607d800110e8300e17507044181f0901d8002802844021350702c2a010602981c050880419c06070e0020c0501d84605088041859607044a40c0901d81c05089892e0c6d90380a110084d8ee0e32004180760702c0a1100b1d9620e05844020a607044020c03ce980a190a988020c6
  | 6, 6, 2 => 0x7016ba110084d8007408804180750727c16110082981c05088a8020c62d0e822010601d9620e0284418126000380a150984940a15008300e176075700a110084d81c050880486136077040a110083181c051c990020c6058a00a111e83193e05471d0020c60727c0a010633181c9f02844182b6
  | 6, 6, 3 => 0x4d0143211008318000002808020c4000380a0c092a941c05089883a0c607016b0110e83193e11008300e176074a40ac4008318000508840261752d0380a0106229816280880418076077080a110083181c9f0280418d060702c0a111483181c0508874181760701422010991581c05088044e356
  | 6, 6, 4 => 0x75240a110084d81c0508d10020c6070142a620084d8000e028dc200c5029d022010602981c050884018306
  | 7, 0, 0 => 0x381611008300ec003d8380aa8088318007b07014220109b0001c0b028447a0c60003a52050880426d593d8380a1100831e8e0e948142201063800000e02844021350002c0a11008302ec00ac8380a110083181c0547044020c03b8001c057f844020c6000380a11008311ac0e4f814226200831cee0e02844020c09b8001c050884018076
  | 7, 0, 1 => 0x701422010604c2ee00070142201290318ee0e02844020c0538380a8e0880418cc7000380a110604c24c00070147211008318000e4f8155001063000000e02830243c5070143211008300ee003b83822010601d81c0b02844020c0538001c9102844020c6aa9dc1c050880418e0ea7a7c0a1100831c00000e0142201062800ee050880418176
  | 7, 0, 2 => 0xa5b008302ea003b8380a15008318000508988020c0bb000000e088302407500038221d008300ec000702c0a15008318f60e02844020c53380000050883024175000380a11008314cc5a3b8380a1100831c1c0508988020c09b83aa20508988020c7074a40a11008303ee000727c0a11080318b40e0581422010638001c0531004183c6
  | 7, 0, 3 => 0x380a110083344c002d0380a11060498000e02844200c09b0393e0508804180770701422ca0083014e0e02844c40106029cf60e02844020c753800000e02840183c5000380a1100831d4c0e02844020c0505dc000e028443a0c03b0001c113100418076000380a1100830b2c00000142a010607d4000e02844180a0930001c11008300e176
  | 7, 0, 4 => 0xac9dc1c050880418e00070142a62008318000002844200c0ba8001c0b0284402136a383816050880418e0007014e611008318000e02844020c22b000000e02854181252d0380a113100418fb23d8380a1100831c00001401422010628380a8e0880418137006c81c050880418c0e02844020c09b1dc1d2902844020cd138001c050880418356
  | 7, 0, 5 => 0x702c0a11008303ee7707014721100831c1c0547044020c0538380a110083026077002681c050880418c0007014020c1e01d8000e02844200c0530001c8e0880418076aa8380a8e0880418e0e0286422010604dc1c0554044020c03b800000e08840180750752652050880418e0002a3822010605d8007707014220109b0001d4902844020c6
  | 7, 0, 6 => 0x118380a110083026e00075000a110083181c050c844020c0538001c05088042617607015fe113100418e00000380a150803141c0554044020c6839681c0547044020c7000001c050884c24a00a38380a1106049800050880418070bb0001c1908804180760003816110083014c0002844020c0b8c18000e058142201053000b40e02844200c6
  | 7, 0, 7 => 0x2d0380a11008300ee0007014220c0f8498000e028e0020c053000ee0e02990020c63b8380a1100830b2e0e02a4822010601dc000e02844020c8b30393e0508804181370001550b40880418c001d0380a11008318000e02844020c10b0380a110083014077000380a110083210c000701422620084da8e0e02844c401063d641c0508988020c7
  | 7, 0, 8 => 0x727c0a110083014e00070151c110084d8000e02844021363b0380aa8088041813707015fe8e0880418e00072940a11008318000e4f844020c03b000000e02844201350051c1c050884018c00070142a010601d81c0508988020c0fb8013e050880418176000001c110e8300ea00058a00a110083180000029d022010628001c050880418bf6
  | 7, 0, 9 => 0x395011008300ec000701422100607d8000e02864220109b1ecee0e02844020c7000000a01060f02ea77074a40a1100831c000e02a042201063000ee0e02844020c62d0393e050880418e0002aa022010605d8f60e05814220106383a520b02844020c7589681c050880418e000702c0a1100831aa40e4f81422010638001c0500830263c6
  | 7, 0, 10 => 0x2d0380aa80880418e000003816110082941c0508804180a09b800000e02844182b5000380a010602878c000702c0a110087d8000e028452e010630380aa808804196670701422010604d20e0007044020c0981d81c0554044020c0538001c050880426076a38380a11008300ee0000038020c1e01d4007b02844020c0fb0000a110083026176
  | 7, 0, 11 => 0x701423610083026e00000380a5b008314000e0284594010630380a11008303e077070142201290300ee0002844020c0505d81d2902844020c0bb800460e0284402136000393e050886818c5a0701422010604dc005a0701422290630380a110083014277001681c050083078c0000044020c0385d4000e028443a0106303816050880418217
  | 7, 0, 12 => 0x701470110083014e00000382a010601d4b40e02844020c0538001c050d844020c60003a8a050880418c000701422a4008318000002854020c0ba800b40e08804180760027c38050880418c000724822010601d8000ea78142201063000b4050880418176000393e050880426c0007044020c0501d8000e02854020c09b0393e0508804188d7
  | 7, 0, 13 => 0x72440a110083026e003b81422010607d8b40e02844020c54b800b40e02854020c6a38380a110083026e7b070151c1100831c1c0508988020c8b3800000e02804263c5074a40a8e0880418e770702c0a1100831c1c050880418071ab8001c050a804180a6000380aa80880426c0e02844020c0394dc1c057faa02201063d48b40e02844020c7
  | 7, 0, 14 => 0x1dc1c050883024d4707014220106029c005a028642201063038160508804181770701422010607c26e7b0701422010601dc000e02844021348303a52050880418077000001c110084c0ea00a383822010601d8000e02844020c03b0001c0b0284418126000380a110083060d4d2d0380a1100831c00000284402130ba83a52050c844020c7
  | 7, 0, 15 => 0x380a1100831a0c00000380a110e8314000e08804181f03b0001c110094818076075253e050880418e0ea782c0a1100831c00230701422010630000a8e3a044020c6000380a110083198c002d0380a110084d800000701422970629dc1c0508988020c7000000a190a80418a00000380a380083141c0b02844c4010638001c050880414136
  | 7, 1, 0 => 0x70142262008302ee003b8380a110803181c0b02a38220106380000055a044020c50003816050884018c0007014220c0905d8007b0701422620631ec1c9f02844020c70727e52050880418fb207015501100831c000007014020c5528380a11008303e0a71d0380a11008300ee00588380a110083180000070142a0109a8001c0508d8402136
  | 7, 1, 1 => 0x3d8380a110083026e000702c0a370083181d2902844020c09b83aa32902844020c7000380a110083026c00075440a11008318007b07014020c1e30028e0e02844021360003a52050083078c0002844020c0b91581c0b0286422010638001c11008300e3560003822010601ca6c77070151c1100831c1c0539844020c09b83a920554044020c7
  | 7, 1, 2 => 0x5541c050880418c0e94be40a1100831c000e4f8151c01063000f6050880418176004a40a11008302ec000001422010605d4000e02a38220c0930393e050880418bf73b8380a11008300ee000701422100605d8000e48814220109b0001c0508804182760701422010602886e0e02844c4a400831c00003b81422010fa83816050880418077
  | 7, 1, 3 => 0x753c0a8e0880418eb10702c0a1100831c01520701422010630001c050880419666000380a190883024c7b07014220106029d340e02844020c05383a520508804180a7000380a110083014c00001683211008314000e02844021f09b000f60e08804180760003a5211008300ec000701422010624181c0547044c401063800000e0880418075
  | 7, 1, 4 => 0x70142262008300ee7b07016121100831cee0e4f81422010638380a8e0d844020c7000380b090880418c000701470110083181c050880418070bb968f60e02844020c7589dc1c050880418e5a074a40a1100831c005a0701422010630380a1908988020c70727c16050880418e0007014220c0901d8000e02a4822010630380a110e80418077
  | 7, 1, 5 => 0x380a1100832f0c003d8380a8b008318000e029cc220109b000b40e02a78020c60003816050083078d4d3d8380a1100831e9a0e948142201063838160554044020c7005341c050880418c0e02844c47a00831c003a07044020c03b0001c0547044200c6001ec1c050a80418c00074a40a15008318000e02844020c54b0001c0508d84020c6
  | 7, 1, 6 => 0x1c0b140142201063800ee0e02804183c6000393e050883024c0e0581422010604dc1d5105814220106383a520508804197870701550810880418e7707015501100831c000e0286422100631681c050880419087
  | 8, 0, 0 => 0x727c0a110083181c0508804180760701432110083181c0547044020c6000380a110803141c0508988020c60701422010605d8000e02844181253b8380a110083181c0b02844020c63d8380a110083181d2902844020c6000380a110083141c0508804181f6000380a110084d68e0e02844020c6
  | 8, 0, 1 => 0x380a15008314b40e02844020c6070142201060298000e08804180750001422010605d41c050880418136000380a01060f141c0554044020c6
  | 9, 0, 0 => 0xe02844020c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1bc05efac010003f90fe847f21fd0801bc05efac010002b78dfc600019800
  | 0, 1 => 0x1bc4a11fff90003f90fe8400df9af7fffffffe00066000a7fdffffffe67ff
  | 0, 2 => 0x37ffffc87ffe358020007f21fd08fe40ca10a43901cf580f1f85621bd08
  | 0, 3 => 0x1bc0001fc87fe22b7fdfffff204000d603f2015886fe23f90200000de02f7
  | 0, 4 => 0xfffccfffac076003f90217bd6f1bffffffcca11ac079fe000000007f21fd08
  | 0, 5 => 0xadff7fffffc7fe33fffffff80019800520080015bc6fe32b78de847ffe4000
  | 0, 6 => 0xd603c7e003780bdc06f017beb01e3f0d603c7effc87f423fff200000019af7
  | 0, 7 => 0xfe43fa11fc87f422b78dfc614fe1c0fd603f7e1fff90bdff90ec006b01fbf0
  | 0, 8 => 0xfffc8001fc87f420000de8429de400000000001ac010003f9020007f21fd08
  | 0, 9 => 0xd60085e0a40101c3580308056ffbf8c29fc0811ac01000358031f86b0063f0
  | 0, 10 => 0xd603c7015bfefffffff20005621bd0801bc0000037e6bdc06fdfffeb006100
  | 0, 11 => 0x377efac078fcc000dfffd6f1bf8cd603fffffffff42000012840001bfff
  | 0, 12 => 0xd603c7e0a4010002b78dfc46b01c2f0521c80e75bfefffc06fcd7ba90e4000
  | 0, 13 => 0x37ff80006efc006fc17bd6f1bfffade37a11ac07ffe2b7fdfc7a901c2f0
  | 0, 14 => 0xffffb5effc87f423580f1f86bde4000fe43cff053f8703f580e0006b01e3f7
  | 0, 15 => 0xade37f1853f8103eb7fdfc67f21fd08ffffff195bf80003580fdfba9de4000
  | 1, 0 => 0x37ff1fc8195effff22047f21fff8fffc800ffff90003f90fe840001bfff
  | 1, 1 => 0xade37fffaf7fefdc000cd786b01daf7d603c70053f87022b7fdfc7d6ffbfff
  | 1, 2 => 0xadff7f195bfefffeb10de8400df9af701bc0509af7f8fdff90fe847f206508
  | 1, 3 => 0xfe43fff1ac078403fffffff94fe1c0cfffcca11ffff600006f00007ffe42f7
  | 1, 4 => 0xfffc881e000001cfff8ffc65621bd08fffc800053f8601eb78dfc629de42f7
  | 1, 5 => 0xd600ca11fc87ffe2b10de847ffe4003fffc881053f80000000017bfff1fffc
  | 1, 6 => 0xfffc8000a43901c2b78dfc67ff04000fffc8001ac07f423fffffffd6fe0000
  | 1, 7 => 0x1bc000fac07fff3f9032846b01fb80fffcca1fac078fc0068017a7f204000
  | 1, 8 => 0xfe408001ffc7fff0000dffe6b01e3f0d603f7e1ac010003580f1f814fe1800
  | 1, 9 => 0xd603c7ee037e6bdf580200014200408adff7fff5bc6fe33580ffffeb01f900
  | 1, 10 => 0x1bc4fff5bfeffff580f1f86b01e100d603f7e1ac07ffffff82000000e0003
  | 1, 11 => 0xd60385e1ac079fe0068cd425621bf8c00037ffe0006fe33fff200029004000
  | 1, 12 => 0xade37f1faf790003fff2001fffffffffe43fa11fffffffff90328456ffbd08
  | 1, 13 => 0x29fc000f5bfef420000dfffff204000d603cffe037e6a1148020007ff04000
  | 1, 14 => 0xd60085e0a4010bdfff820007ffe400001bc05efac07efc2b10de845621bfff
  | 1, 15 => 0xffffffffac01000006f017bfffffd08d603c7e053f8703fff820006b01e3f3
  | 2, 0 => 0x1bc05ef5bfefe33ffffdf856ffbfffffffff19fc87f423580ffffff206508
  | 2, 1 => 0x53f81bfff90fc805621bff8fe43fa11ac076bc3f90fe8400df9800
  | 2, 2 => 0xd603cff0a4010003ff820007ffe4000fffc8007fc87ffff5802039a9dfdaf7
  | 2, 3 => 0x29fc381800066003fff33ffff21fd08fe43ff115bfefe33580fdc000de02f7
  | 2, 4 => 0x520080e7ac010bdc06f017b80de02f7fffc80015886fe23580f1f9ff206508
  | 2, 5 => 0x520080e75bc6f423580f1f86b01e3f0521c8000037e6bdfff8ffc66bdfdaf7
  | 2, 6 => 0xd603c7e00006fffffff2003a90e407329ff300053f8703eb7fde87eb01e380
  | 2, 7 => 0xfffc800053f89ffffff203980df9af7521c80e603780bdffff200014fe1c0f
  | 2, 8 => 0xffffc7e15bc6fe33fffed7bd6ffbd08fe4080000378001c06f017bfffffd08
  | 2, 9 => 0xffffffffffc7fe33fffffc67f21fff8fffffa11fc87f423ff8fffe7f206508
  | 2, 10 => 0xffffcffffc87f5efffffdfbffffff8cd7a3f709ffffffe3fffffffffffdaf7
  | 2, 11 => 0xac437ff0037e6bdff90f3fc7ff1ff8cfe5ffa1603780bdffffffffffffffff
  | 2, 12 => 0xade37ffe03466bd3fffed4200df9af701bf35e800009423ff8ffc6000027ff
  | 2, 13 => 0xffffffffac3f8fcfffffffe7fffff8cffe3ff180000000f5eff1fb800e0003
  | 2, 14 => 0xffffc7eea43901cc06fcd7bd6f1bffc01bf35effffff423ff8fe847ffff900
  | 2, 15 => 0xfe5cca1600000003ff8fffe7fffff8cffe3fff80000001c000000000d19a84
  | 3, 0 => 0x53bc85ee00009423f90fe8400000408520080015bc6fe33fffffffeb01e3f0
  | 3, 1 => 0xfffffffe0378001c000017b80d19af4fe43f7e0037e0bdffffffffff21e508
  | 3, 2 => 0xffffcff1af7fefc3580f1f800df9af7d7bff7ef5bc6fe335effdfa000e0003
  | 3, 3 => 0xfe40ca11ffc7fff3ff8ed42000e0073ffe3b5e800000003fffed7a00000073
  | 3, 4 => 0xfe40ca10003801ceb78dfc600019800adff7f18003801cffffffffebdffb84
  | 3, 5 => 0x1bc0000000000000000000000002f701bf35e1ffff6bc006fcd7bff21fff8
  | 3, 6 => 0x1bf3509fc810003fffffc600000000ffe3ff19fffffff35effc807f21fd08
  | 3, 7 => 0xfe5ccaf6000001cff9033ffebd1fbf4fffffffffc87f420a10020400019800
  | 3, 8 => 0x1ffc7fe33f90ed7800000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6ec07bbcffc4903e44fe1173c51240e19a2481cf34490297889c673bb99bf
  | 0, 1 => 0xe19aefbbfffc49039fa89e670cd9a62f99bfcc5c226608861976df8c446640
  | 0, 2 => 0x1db7fcf144f431a281200f32edbf1e64cb3ab43bb1cf1a2f1f850811000
  | 0, 3 => 0xe19a2481cf344f029fb89eeffcd1240e113f0454b044e03e4488000c3aedbf
  | 0, 4 => 0x1eeccfbbcf36698be4488ced2f1139dfffeefbb8d179ff419900cef3cd9a62
  | 0, 5 => 0xe5fa2799cff44f339e6cd3170c512405811d8454fcc4e7697889007ccd1240
  | 0, 6 => 0xc08bc4c1cffc4f7402201206377e3fdc68bc7fbc2244003fff89ee80008822
  | 0, 7 => 0xe18a2481c226608a86089001cba1c0fe7fff7fffffc4f77e44cc1173cdfbf2
  | 0, 8 => 0xe79a2481cf34490000076117ccdfe62e1122001c33449039e689207089f822
  | 0, 9 => 0xc68a07a0b433b1cb1a2b12073ff13cc3974281b8ddc0f741a231e800446240
  | 0, 10 => 0xc68bc7c1cffc4f779fe892052b1118c06ec0481cffe6fff866ff31634563d0
  | 0, 11 => 0x1d3658d17bfcc00076d952f11200c68bdffffffff98800032ce8000ec22
  | 0, 12 => 0xc68bc4c0b42bb0ce97889c0634582605819d8c5cbf66fba86289202d0eec62
  | 0, 13 => 0x1c3780003a6cb866c93053f3139da18224018d17bfca97989c6e045e260
  | 0, 14 => 0xffff34c5f226608b1a2f1fef3cd1240deefcffa7220700b1a2c1306345e3f0
  | 0, 15 => 0xa582270030c8103786689207c89fc33fffe2799cbf449031a2f5f97ccd1240
  | 1, 0 => 0x1db643ccbb6fffff8b26f3cdfbf2fffe249bff344903840f810000089ae
  | 1, 1 => 0xa5e22719cf37efcb866cd3163458a62c68a078072e8700a97889c652f513cc
  | 1, 2 => 0xe5fa2799cffe6ffe9d988cef0cd124006ec07998ddf8ff7fddfedf8c006400
  | 1, 3 => 0xff9bffe58d178983866fd311cba100cfffeec81fffe698b9ff89207fff1240
  | 1, 4 => 0xfffe2c9a0003b0cff7c89c670899822fdfa248072e8600b97c89c60f76efff
  | 1, 5 => 0xc68acfbbcf37cfc384488007fff1241fffe2c8072e8400000000cef3f5f3fc
  | 1, 6 => 0xfffe249ab43bb1ca97989c6f3f51240e7ee24818d17b98bfffff3153f71240
  | 1, 7 => 0x64001b8d17bff819830ce73cd9be21e64cb3bcf37cfc01ba01ee7fbb1000
  | 1, 8 => 0x1e640001cff7eff800076df6245e3e0e19bf4c58d1789831a2c1f01cba1802
  | 1, 9 => 0xc6efc7fbc316498302281200c32040da7ea27b9cbe66ebb1a2f7f973cdfa62
  | 1, 10 => 0x6eccfbb431449031a281e86345e3f0c68bd7e58d17affb9fe89200c0a0c03
  | 1, 11 => 0xc68b07e18ddf9ff78648900508110000665db7e0003b6bbfffff312c080000
  | 1, 12 => 0xa5e2271bcffc4903fff8f21fccd9a62f977f85ffffc4f77fddbaced3f71240
  | 1, 13 => 0x3974201bc334490000074df0f32019dc68bcffbc334490060076115ff31200
  | 1, 14 => 0xc68a04803ccbb6ffffe89207fff1e4206ec0481cf37cfc295888005081119d
  | 1, 15 => 0xe7fbf7fd8d140f401ba01ee7fff9a62c68bdfe472e8603bf7c89006345e3f1
  | 2, 0 => 0x6ec07994fdc4f33ffffdf953f713ccfdfbffddf22ff08f022f7317c897400
  | 2, 1 => 0x401110443dd81f77e44fc1153c513d0f913fb7fcf36698be44880070cd9a62
  | 2, 2 => 0xc68bcfe034099047ffb89207fff9a62fffe3485f227f08b1a2f739fccdfe62
  | 2, 3 => 0x3974381c0002208bfffbbeefc89f822ff9a27814bd44f339e689e0027403cc
  | 2, 4 => 0x1a05d8678d140f747bb03ee8f7e0fdffffe2c834bc44e331a2f5f90f32018c
  | 2, 5 => 0x5811d8674bc44e331a3f1f8e34debf25819d8c5c337f98bf7cffd773cd9a62
  | 2, 6 => 0xc68bcfe20003b6bbfff89202d0cec72f977304472e8700a8598806e34563d0
  | 2, 7 => 0xfffeeca230c99677fff8928fccd9e625a1dd8c40d100f43fff89289cb81c0e
  | 2, 8 => 0xffffe7e14bc44e77e66cd3172fd9a62fffe248030c810341bb33eefccdfe62
  | 2, 9 => 0xff9bffe57bc5de33ffffff77fffffffffffe4c17205d003ffeffff0e30658c
  | 2, 10 => 0xdeefcffbf227f0cfffffdf97fff9beee593f745ffffffcbf7efff77fff9bff
  | 2, 11 => 0xe59b37c5c73e69cf7a2f3f87ffbffbff917f8460ddbbffffffcdf773f7f3fd
  | 2, 12 => 0xa5e3375dc3164983fffcd3170cdfe73e19b24c00cc99676ff9bbce8000659d
  | 2, 13 => 0xbfeeefbb8d1f8fc7fffffff7ccdfe62bfe627180000300f1a2f1f800080802
  | 2, 14 => 0xffffe7fa3419914787fcd37f2fd9beee7ff34c5ffffffff9faf9307ffffa62
  | 2, 15 => 0x1e74db3e00000677ffbfbfeffff77dde18be4c0000000346010200f0c99a22
  | 3, 0 => 0x1eeccfba00019003e44f8100000040d1800c8017bcc5e37ffffff76f47e7f1
  | 3, 1 => 0xfffbfffc00000000000000070cd9a62ff9bf7e581160983ffffdff6c01e420
  | 3, 2 => 0xffffeffbcf37efcb7a6f7f970cd9bffe7fff7ff4bc7febb9e6f9f800020001
  | 3, 3 => 0x1e64c801f337f98bf7ccd1100040040e7eb24c000019047fffc93000000011
  | 3, 4 => 0x1e00cb20041bb1ce978bbcef0891000e5fb37dc04180147f7ecdf773cd13c0
  | 3, 5 => 0x8804800003b08860406010332019de19b34c5fffe698be67cf31ffcdf3f0
  | 3, 6 => 0xe19b34c430000003e6689200032000de5f3f75dffffcff39e6fd317d8bfc33
  | 3, 7 => 0x1e6ccbba0002208879932cef3cdfbf2ffffffe5feeff088600020070819020
  | 3, 8 => 0x1fbe66ebbfe6cd3101020011
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 451 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 451 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 451 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 451 then wireAt i else 0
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
  | 4 => 56
  | 5 => 1168
  | 6 => 2124
  | 7 => 447
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xff035542fdf1144cec9ac338e9f74e2ae95ffb74e5842f96dfb56bb7d161794ac85ba19bc5a41a5cbd2a8093b6346f6bb4d61475b3e7b17aab366affa989ff08a49d7c3fa468b257a1a949a89fc890459a3dd61697c6af7395ff75bb920eb7ca8fadbba28ecd16f18db0f731891920eb88d91537855bab3a7cd630d17a5ec5f178a8fb227462b92b746031e670342ded6ecd3a8867bbfa725ddc0b085323cb9e4c9eb0f04374e34d40564bed36a11d5c2ec937812bb85a2a21e9e4e21b4eef881a848c2d1189cfb00f2b44c10eec8da00d16b11c0a9bba5d041356cb0347e366
  | 5, 0 => 0xc436bd20b47b0f00b3bb6c70b1d2be60af3f8cb0aba712b0ab9c1760ab94ae50ab5689e0aa7ee770a9bba5d0a7b19d20a78a5e60a53b1a80a1a96f90a02148a09ee484109e9bf3609d1063809514c550941f5fd08beef5a08bcc408084d98a80830136f07b9cde607b337470790d9fe077b194d0779d1eb0757c62706cfb0b9065910130631bf700631958a059dd7b0058fe46504eba97804cac7da034bc5c603247d910322a40f0321d971031079e702cdb14a02c265e302b3c0e802a94fd302a5fc9702a14a290297b43c0261d5e10243d8e001dc525f01c97a4701aa0a15018e8e1c0183c6ad017012be0105459d00fcb31c00b068c200afc3aa008fe157
  | 5, 1 => 0x1a248ff81a1d410a19fcdcbd19ef79a01951d051193b959e1920d99218cf6efa1891d248187e278b183d1b921806c40a17c851ae176ce339172f4eda170436a916ff263416dff6e416daf362164b482015ee0f3615b3db32152c0b4d14f51ce0149a1db6147c12551414782f1338589d13159bae12f8586f12f13c5012cc991c12c3b5cc11fb318c118dabdf115d4f5011117d981001f6ae0fffd3410feb44b40fde96530f8615460f6bc4980f69755b0f49110e0f2832c70f20456f0f0c6b6d0ef53d660eec8da00e44e3c10dfe629e0dd849400dbf34970d7dc0de0d25c39a0d23b8f40cf7a48f0cd4d1730cc7b6410c99820d0c678d7c0c5662ba0c4fb333
  | 5, 2 => 0x28ba3aa628a798bd28652aec27cb02cf27914ea72760f5782754a90626de79bd26d7c72226cba242268d215a262f8b9e25de69f025dcfae225bcf4cd258910f32575575b254092b924fb267324f0f5ea24bcc62024b53c4024af74b5246b0ba324049ec2239b22642325b5002318092d22ba7db32283041421e6b7912156b4952126687d207b9026204f978d1fadaefb1f9c9feb1f99cc461f90ead11f3f002d1f2c21e91f136d091f12546e1e8492181e7baec81e3f81531e32c8581dd36ff01dc51b581db15f3d1d16a8981d1305731c8e79651c871acf1c8009fc1c71cf551c3786351bc7e2321b58b7801af1a6711ada32851ad5ff031ad5f1001a720e0c
  | 5, 3 => 0x3791045b3752cdd7371896cc36f3ffda36cccfb13687beec35d7e01a35b5669f357e7635356acac6355bd41834a7e8a633dfcac333dcc1e533be1a05336e2a71336e06553327125532afd7ba32a048343282cf1f327668ff324bcc6b32451a563183d3373180c9c7317acda0304f458e2fe01a2e2fc056dc2fbfb5e12f9f757d2f550c8a2f2604472f2513772ec00ae82e63d4c32e1f74712dfc18cb2deb890a2deaa53a2de775952db479a82d755fbf2cde324f2ccb546f2c1477fc2bb017d32ba84f752b9c47322b8595592b76f8282b27b9cb2b14d6b52b0812bb2aef4ab92ab6ff172a916f9b29b89ad0292b0bc42922d55628cce7d728bcc5ee28bc1549
  | 5, 4 => 0x44363c404420faeb43f8556c43e484cb43e1ad45433ff154432acfee4307d17d42de3b3042b64c0b429c5b87428f40554213ce1541d5a75a41d1fc754101cdbe40b9879a40b64eaa4064196a405cbf734030840f402453ce401344be3fe6e44b3f8af37f3f4fdf5e3f28cce03f26b7563ef56ef33eea7a0b3ed3df463e80ba7f3e46cf5b3e33bf9e3e2a4c253e2804103d8d0da83d5bd5313d2a12e03d1746b83d0fadec3cf096473ce7fedd3c4e73f53c2e994f3c2d1b2d3ba9a30c3ba04c273b9b57663b5f2ef03b576e793aef470b3acf56263a57d85f3a16fd9539fc27c839f2802139e087ec398da43438f5587438ad36e63846c47a37d4a48b37a04d97
  | 5, 5 => 0x51f6b4d551f1727351ae9442517afd6e516ae30b513d960d512587d5508f021350644f7a503a1a43500277d24fe4cb1e4faf096f4f745f444f71f2ef4f3f26344f3357864edb49ba4e96024e4e7e3d654e77bed84dfaa5094d70eb764d592d9c4d072c984cf6d8ee4ce32db04cde85494cb866b34ca5e6564c8da7f94c8a487c4c8377704c5fefe14c5136554c4a77bf4c26bca64c1ae5394c081f7f4bfc22cd4bb6680a4b35272a4b2da3ea4b2226c64b108b22496709794958bb234930df794899f8d34807f37a47e2191347c9c9cb47c3799b47b28549475159c4472985db46b6b92e4617139e45f2b440458996934530ff6f44c3365744b15d90445cb595
  | 5, 6 => 0x60d3644660a5d160607e892b603310ae6021cfb45ff470145fe6e4605fd49c0c5fd2687d5fc496ca5fbbe17b5f9fd0845f611ede5efef6c75ea43bb65e918ebb5e5f51375e3af1d95de9ecf15d8652bf5d5b98bd5d0ee0315cbeb56e5ca5eef55c16f0fa5c02eb9d5bb27f4c5b6f436b5b4596785b3f2d405b041cce5af93d455ad018145a7add865a73d2f05a3ff5f95a32c9ba59dd31dc59cb1f0c59648c8c57dcd3de57be753e57baf84757708a575768e94c572b5a7e570e514256e716ac568f45b0560f469254fb504c54da28e654c1cf9e546583415464297c545a6782545366b85412393c539f991b539db72852da8f8752b05ca75228c5855214db18
  | 5, 7 => 0x6d435a376cfeecdb6ce020e06cd585f36c55b7dd6c3d33146c24fa456bbb02ca6bb265956b918c3e6b8d213c6b3b6fa26b3254da6b2ec0e66a5d18b16a4647cf6a11d46469e1b90f69b320a469683275695759f0694c8ece6943448268f8300268aa9abd688ce8df6863299267f69af067a724ca678763cd677965d16743173b66e0258066cdaef06624e57a6616cfa2660c094665d0be9e65b8981b65b2595365a7a4426574db77652f3f14652b6b4965229d05647a8063646efa3f644396d66428210963ff103663bf9cb3638bcb0a6323dc1863231e7a62c64a3e627b40da6261d7ac61f38bea61dde3ce618ea94e617f5b756158c618614ac72560dabe3d
  | 5, 8 => 0x79cb5a6a793c73ac7919f135790d8a72790a5e0078fd649178ea434678b5aef67852da717827115f77fefb5e77d2a05f7749853a772ac203770e328a770b84cb7706e0ca76d9cc547629466475cc901b7545c9b97520501c751440647506f30774daa429745fa47e741cca02740f5e8f74026ad173dcf94573d3d0257350e2a5734ac88973417ade733b1c7e7304381973004fcc72b000997223936871f1a24171acca257167d63b7160c3fe71411cb4713c73b1712b309a70daf44d70bfd4f5708c40eb70860cb270848a4d707a404f7063a8ee7056ec05702511776fc324fd6fba0a356fad33806f543b886f4506cf6f2f54456eb7c1c06e72b8436d7dd16b
  | 5, 9 => 0x88b7d346886d3fc387f571198776ed168757185086baf5dc86951467868e04348682ae19867ce0f0866d5c2186476371861e76c285d1407f85388cc984ee1a4384e0bbcd84df740184a161b78450848b83f03e8683d52f2883c8788683ad2b2a83a0c3d383974f16838ffdb68338758a83238ac082b7462882a8bfa08254f05a824b018481dfd08e819ed115818b821b8126255580fe78ee80f52dfe80a9b581805fb005805e4680804b40df7fec20777fc24cd47fa6dc4d7fa509d77f4430277f1868927f0f95187de445747da9a3277d9b50407d71f8a17d4ed0207c4ba2777c4141777c1ba1ea7bf9a18a7be5e83e7b5a5acb7b1b024d7af863c17a262167
  | 5, 10 => 0x9a420a779a1fd6439a13948d994b242798ff755198fa57c198d59dd998d1bd6198bdb22098ac17c698a804519823195b97cf6dbf9755a683974c8bbb96dd29ce967f0d2e964a434695bbfa2895970db9955bf5bf9462b3f7945399129426db4b936db8cc92764c85920a5906920174ed91de7b0e9145a22a91082d0390fbde0990df1054903b5d048ffa53ce8fdd365e8fd074998fb25c538fa480ac8f6f92df8f11e4f98ede4ea48e735fe08e333d298df09ad98dcedd008dbb0c5f8d6613338d56c5b38d3b43108d344c3d8d26087a8cf2e4928cc1c09a8c8dab7b8c8352068c49f3738c322c8f8b6449c88aabc59c89ab87ce89860d7088df732988ce4a4b
  | 5, 11 => 0xa9c8476aa9a356eaa99d862aa9100b4ea8cc362ea859e0b9a838d604a7e5dd9ca7c00f32a7b7d078a73bea18a67a8be9a617fd35a5c645c0a5a1c4a2a559b54ea537e952a5047a27a4fd0ce9a4e01856a4d5e914a4cb8f9fa4687920a45aa6a4a3bc7c6da3b3bd6aa389c412a347e8d9a2f40335a2ecdc51a2d6a0c3a262dd69a17ac769a15f9a65a0fe6a13a0de6f60a079db5fa0323f269ffce7a69fedc9b79fbc9ef99f6521e59ee3a3869e105a449e07c4f69ddd2b4e9dac0fd59d850a559d80ca629cb3c1399c147bb19c1058fe9bf226049bca12009bc410a89b91a7209b6bc8599b2fb44d9b29520f9b141da19ad703ec9aa84f999a6589a79a5a6a16
  | 5, 12 => 0xb79d277db6ff6c73b6a4667fb695a617b627b2f9b5f44d6eb5e6a673b573e3b0b5615e86b54d8de5b5470e48b5393358b4d4b083b4af36beb433a045b42aee88b40c4e41b3f40bd2b3d2680eb3aa9ef6b3332431b3135bebb2d7ec12b2bfdda0b2b85cc1b2a5c7a7b232b73ab1e62224b1da024cb1c68c13b15deb61b119fafab116977ab0f9a4b5afea7d58afcbb800afb9cd7bafb2bcf5afabeaeaaf71958aaf01f2ddaeda9a70ae4581d3ae32f74aadfb2fb5adc80784ada66f4cacf62320acf24c17acce6adeac997cf0ac557d9aac4676eeabf00de8abe36b13abe10420abbde1d0ab8006afab7ada60aaf442e7aa2fd62daa2e8410aa210db3a9ca5acf
  | 5, 13 => 0xc2a69f27c27f03fac276c1a9c2702c46c20ac5b3c1f16c3cc1d63109c19da270c151e8f1c1433023c0d31113c0a21e52c02e0b86c01ac42fbfb12addbfa83060bf9fe1adbf4d9784bf25fe62bedd7a9bbec78bafbe7d3b03be68dc37bdfbaf28bdfaa7b7bdf0448abdab6befbd9b0ae4bd8026ebbd6a612bbd4c0727bd2c7417bd1f7124bd1ea264bcef333bbcee7745bca2d123bc5c9e7bbc4b0027bc34e635bbde3738bb8351b9bb7787a7bb223b64ba9e4907ba62309eb9fb990bb99cb93cb98e661fb9844959b97f72b0b970fc94b95ed92ab92c785db923b9b5b8fafd81b8dc38a8b8d348ceb8b2fdf8b8a4108db89fbaf0b8904d17b86a1beeb7a7fb0b
  | 5, 14 => 0xd1cc86f2d1cbf8add1ae4adad135d870d0b25987d0917d70d09099a0d08d69fbd0818307d061222bd0160e99cfe76057cf513f43cf00245dcee37b79cedf76efcdffc937cd8e3987cd8170f1cd5a4f5dcd2b8a7ccd1415cfccec36d4ccca6ad8ccc40849ccb9fd60ccac40b8cc7299dccc6a28b0cc33711ecc05b4a0cb17515ecacf62e8ca894606ca40ffa2ca37430dca142afdc9f55eefc9bc154fc90d48efc8d0858cc8a4759fc865d26fc862e933c857a8a4c8441299c7fb12f0c7a05369c75b30a6c7110009c7041029c6eb26e2c604a657c5ffbbfcc5a41a5cc5a03213c431570bc42f675bc3fca8fbc3bfa4c3c391ce9fc312a3b5c2ed928ec2d230bd
  | 5, 15 => 0xde86cde7de45543dde36a013de1b7a7ede1773a3ddfd62dfdde7dda9ddd2db93dd84bd15dd384654dd2faf1edce6f9b6dcb6bbd3dc69a0b2dc47991edc0e8547dc07e25cdbc621cbdb5a576cdb2decf7db1c29bedb1a6e56dac939b0da976febda303c6bd9d2c06ad98b9357d975ad84d916c2b2d8f06ce7d8ec1368d8b46665d87e5f8ed876491fd848c9f9d844a0a3d81bd0ecd7f95f41d7e489bdd7dd629bd7933fefd77812d7d750e051d7272479d6a84183d6947463d60931ccd5feff00d5d80359d5b29ec4d5afd82bd52cabf9d500dd83d4eb0ebcd4b2eca3d4683e24d4659065d4530ce5d3f31f4ad2ddc1bdd2a4d1dfd29c07f0d25cc6f7d1eabfe3
  | 5, 16 => 0xec9f3d46ec9c7c70ec4e671cec1b2fe5eb8f2a81eb8d48c3eb831a28eb776ca7eb4607bbeb0273f9eaff1025eacc7218eacaa73beaade7e0ea965bbfea8e57d7ea1a61d8e983edc2e97b1c94e96e513be93ba7eee8dd23f1e8c9c0a0e8bd0804e89a77e3e8653708e842d56ee7fcc364e7d6f3d5e7b08ef1e77e5823e6f05935e6e4b498e6dff74de6b87fe8e66ffc21e5fb5dbde5b10b69e547c4e6e512a871e4b0ea4ce4aa83f8e4a990d8e48a8095e43552a9e411011ae3dd81ade3cba03fe3bda8dce2e21f57e2a4712ae26f9304e1c88dc4e18e1a91e14790c3e118c325e0be3762e07f4b2ce06b88bae020a313df6d954ddf4c4dc2debcc21bdeb38044
  | 5, 17 => 0xfda5d19dfce3cdb4fcbe3df1fca003c5fc852a1afc7d9042fc3cb8e2fb2d49d9fb274382faf0828efaf01b04faecaec3fa7f2eb2fa375365fa0fe16dfa0b22b5f95e7a33f94ff966f8b53af8f86e293bf8651294f823fef6f8231b26f81feb81f81b2d75f7bf9541f79dbb1df6f63e66f6acffcdf68d91d6f65980ebf630bd9af58083edf57d24f5f46e5faff45689cff42a1bd8f4058bc5f3437d7df3117749f2f48b35f2cc9924f28abf84f1d70bf3f09f7154f05cdc62f025a034eff56ab9ef9ccd54ef3886a8ef1e2b1feef53c0ceeedb22ceec6adb9eebbc822eeb0ad9ceeac70a8eea9a09ceea3818feea21733edf815c4ed7d5024ed559a17ed507f19
  | 5, 18 => 0xffd72229ff4e106bff074676fefdcd7afee76a07feda6899febbf910fe9cc836fe97b94bfe3fe84ffe3ac309fe030a87fdf1144cfde2d5d5fdcc5a23fdbc2385
  | 6, 0 => 0x809143808054bf807baffa207a6a24307a08cec07956c21078db4ad0784f13d0772879507659aa6074df09906fd628406ace8df06a6168f06922bef06619de20641460f0628cfec05eb646f05c60ffd05ae651205abfe72058847cc057e6b8d0577dcef0574b3cc05616d1d05427a1e0514ee4f04c3bc49043f57a203d4f20103c96df003b7a8a903b796840352024a0301517902f700fd02ec552c02e789ba02dde54b02b3c0e80291f4ec023a23f0022e595501f3239a01e164300198f166018b3ef60171f03a01675cc801337a4a012b00940101d65e00ff8a8d00fda90400edfc5c00e448e400b85f2a00988272008dbb48007e1eec0072984b0051f29a
  | 6, 1 => 0xf31366a0f2a314a0ef839870ee807b10ecf7e430eb7f6fb0ea58fdb0e9f36a90e88dd680e3eefbb0e3b6a980e10540d0df09feb0dbb5ba00d9bc4600d955a9e0d63827d0d3d9cb00d15dc7d0ccaab9c0c97f5190c8240e80c5d471e0c5bfe770c41349c0c2e373e0c21f7b80c1d021b0be745f90bc014940bbbcef60b9f8d6d0b69e3d20b68079b0b31ea9b0b1190180b10396d0b0c4c850aec0c210a7363370a1a96f90a10494509e9bf3609e86dfb09dfeacd09ca2f7909bd6021098b4d37097b22780975abfc0968ea900961e184092d16930923517c08ecc81e08e5c79808d851ad08d2d43708c94a7908bc0d8108950e49088e27220880b3610865146d
  | 6, 2 => 0x15a524e41579f7261569adc7156609b4151b9c0414fb590614f99a1c14f8920714f310ef14de6d0414c61f7c14b0c0ec144d16c7143f18e614313dd8140197f113e581fa13c5ab4513ad934313a093cd136fbd0c1365a9b11348d9f8133196e912a2c9fe129632f71289e95a127bf8c71266245d1255020712483c3f123608d91211f21e1210df18120c14fd11fb318c11ba513a118dabdf117b9b0a11681b41115fceec115886ef1120911c110bb437110ad0fb110a812c1108d4d81100b5f310f4fdf810e3b3d210b2eba110626993105f43381047ecf1101459470ffd50880ffa72b80fec85670fcc8af90fc5616c0fb8b96f0fb695700f9401e00f73c17c
  | 6, 3 => 0x1ddab7b31db20a241d92e6271d6753d01d3667181d2777031ce9a3aa1cd0dba81c353e581c2daf401c139a9b1bf470101bf181331bc2e7d11b9a2bbf1b5bec861b130ee71b02b49f1afb959e1ae6a9b31ada32851ad010b41aae3e671a8df55c1a74ad3d1a720e0c1a58787e1a4d739c19fcdcbd19a50bc1197f6a84196b3a75195a4f7b19592c1419530258194a533e193639f518dd5d5318d5e84618cf6efa18bad5e418a94f3d186912ff185625c31801c43817fa5bd4177876821755a4a51747ef931741e762173d961e172253601720d1bf16fe00d416dcb76216d645fe16afde93169a64331673e0431650005c1618cf0f1603506515e9e4e215e1e69c
  | 6, 4 => 0x242661d823f7e92423e4002023cd840723c08c092385a21d23625ab623548a1e2312c33d2301f35422fc448722d7a0e922bc7a4a22a4b1e5229797a2228bf9692278b91d22761c7f226ce6bf2264a94e2261c5f421f5701421ef4e9121e5d39421de4b0821de019b21c3601121ba231321aa1f1d2175542c2156b495210e4d4120f4c3bf20ec0075209b4ff620976a3f2091f630207423b8205e97e6204879841fe8ca851fdda9ba1fd48a081fc401311facb8561fab471f1fa6dc9e1f9ac4421f8c9b4b1f7033c91f4b77d61f35f3c21f2bc3b41f17085a1f1140df1ee9c97b1ee02dd91eb522651e940bc01e8492181e53b2071e2cc11c1e1b95bf1e0a5f82
  | 6, 5 => 0x2a01f20a29f3199729e43aaa29ce8d8629c39fc329bf584329a0c4882985a5202976bc8a297347f929636cf12952bec5291d9294291274e6290bb31c28f9de4e28cce7d728c37e7828bd821a28bc154928bba05c28b930c128a780d128902a8a2857403328436f922842b0512802d1d12800360327ff330127f6552627dc3f792796f78e2793dacb276b1910274709eb272ff8042723b553272344952703474026efd9e426e19bf926c9fd0f26b5e28d26872d5425bcf4cd25b8910225813dcd256ed3c325631d912541f2a8253929ba251e7d0d24c565e924b53c4024a2698f249d33dc249a1512247ed49d246b0ba32466582724424416242e91f9242e3b57
  | 6, 6 => 0x30e710b830d6ffe230d5e80b30b5a7a7307307053071178b306555bd305d61bf3050d7273042cb2d303af158301552d12ffedd792ffc32442f8a24fb2f7931982f64f1df2f3d66202f2604472f15db7c2f01bb342f00d7642ef81c2c2eea24e32ecd3e5b2eca6a882eaf2b872e8b00b22e0eac1c2e0bff712e016b932deb890a2deaa53a2dddeb912ddc104b2db5bf032d55b0c42d3fc5182d08502e2cf8fe852ce4118c2cdeb0ac2cdde00d2ccb24ed2ca97c632c999f432c36b9672c2ba6c32c2009352c06f89e2bd1d9282bbb15d22b9653612b7765592b6f35232b4d31872b13ed9b2ae6c63f2adf57cb2ad6e9632a7ed6b22a7de32c2a1e13e32a1704bd
  | 6, 7 => 0x3876355837e301db37a4360f377e315b3763c881374372cf3726836636d17dee36cccfb136c63be936b08dcd3654b14c361783c236175e9035f1639735ad773a35a2d593359eac3d3593237a3585e625358321713569b5c2352923003527df7d3521824335187f473511a8573500c66734cc12b634cad06c34a85e033497dcfa348c76163443f9a434024d1d3400e6f333d4f9d533b738493368406e335b4c803319a7ee33196ed1331424d133008e2d32f67c00329b1889325cc3c53251065532451a56323d745e3205e4bd31f4d5ad31d6c71d31d673bf31afb4b63169ae3c3165f2213160a0e1315cb0ff31531556314741ec314573c93128655e311dcebd
  | 6, 8 => 0x3f4a0a253ef4a0a73e72efb63e6f38e83e6ec0e43e6bd96b3e26948b3e098afa3e084d953df382973d9e1bd63d95d1eb3d8a30413d8289b63d7f209f3d6e2c573d5bd5313d3a40dc3d38b3ed3d3043a23d09fca93ce89adb3ce252ab3cc7a0e73cc4f7dc3caf80493ca7f3e73c6da0a33c2c3db93c19bdd03c15c1a03c08d0233bf267513bdf984d3bd19a6c3ba884183b74a59f3b71d4df3b6bce423b6818073b64af123b576e793b502d9f3b46b5873b2eca0a3b28c1d23b26d2b43b1f6be53b04b7e33b023e923aeb52103adc66a73ac6721f3ac4186f3aad94143a1ad8d539d79fc639c54d5839b86827397af5cc393b917b390e616638f6a341389a511b
  | 6, 9 => 0x476f8371472d45c8472c8760471816cf46ff5dd146f7692046d33e4b46c87548469753b54672af5f46671f6b464c7b3d4625a08e4617139e45bf42a2459c1d8845812a0a457f4817456d393945508dc7453c0abc4530ff6f44f1b9fc44f063d1444f363744363c40441f0b1543daf33c43d9318343c6e06843aa6ef04386f1964381608743789827435de18e434e45bc432df373431fd29c431f26fc43029e3c42f49d6e429c5b87429235b0428e172442610c21425c7867422e010e4216cb1f4213ce15420af5e64206d5fa41c612a041b6074f41a5e29e41909a5e417a5e8d40ea7f7e40a1732b40594fc73fc99e9e3f87e5b23f84ea353f687b893f4b84d9
  | 6, 10 => 0x4f9553574f6ec0ff4ee863a64ed2d6c44eb8e0a84e6731aa4e615d3f4e4caadf4e0d0b184e0034834ded688c4dccdb544d868cf94d7352b24d23812f4cf6d8ee4cef03354cc2d9d84cb46cdf4c7768a74c6a6d394c2186e84c067c424bfc22cd4be64e944bc1137f4b8a6aaa4b80938a4b5d6b124b55fc9e4b4df22b4b3137db4b0a01de4aeed4c64ad75bbe4ab52ae44a9c29114a8da9904a64831c4a37336b4a2cf4f24a2496634a2491104a1f04b649f357ec49ea030f4995e5154970cc8e497083214965b331491e25a448dd25c248cde50648b9552448a411eb484382db482dd17c4829ebc5480ea6f14807ec624801b42c47fd92ed47e2502f47960377
  | 6, 11 => 0x57d54cb357a800f857a065a5578c603c578aea255780d50a573cde4056f5181f56f48d2756ea267d56d3635a566f58a156508b2e55bdcd8d55bb59ff55a5bbbc55a2a07555a12da25575390f554397535542196054e8324a54dfc56454ddcc1a54706193545da673544ebf1b544a4549543aa4ea5407ed0954070b6753f0c1b153b055a0538ac9a4537707a35329f93752bc4f2c529ced27528418ab5232f525520d8af1520a4c405202ca4351e2937551dc96f451c9750c51c8754f51be5441519f5a39519473905142afcd51356abd5113558c50e9abd850d3c354509d8917503fa742500e42c15002e8814fefb5604fec73a84fe91c144fe4cb1e4fcb7de0
  | 6, 12 => 0x5fb67be75f9de47a5f8491825f7583615f659f045f507eba5f4ea8085f361adc5f10b2e15ee994895ecbf8cd5e877a5f5e850c2e5e81c4ba5e5f51375e5e49815e39395d5e0f9ac35df55e6a5dee83095de45b215d83e51d5d6620b95d2c8bd25d2506da5ceb35a15cdaa12d5cc93f5b5cbf74155cbe457c5c54592b5c216f1c5c1f20165be879b25ba9b3515b9f66a55b9368795b883f5c5b69a3745b5b18b55b3f2d405b3ce16f5b38b71b5ac8c95f5a80eebb5a6795f75a3609185a2e3caf5a2de23b5a07824059b1a38c597a6273596d4814595ca21b5951a1225916ad9958f816ee58e1c91e58d4a76858c1b66f58b3d624584a8e2857efe34557e50530
  | 6, 13 => 0x670fe21466ddc43e66cfb79666c4266566ac3273665f90e9664ca8b26641537665fe5af165fc78d765fb3f7065c3bc5865a7a4426595a3c7657ecc5b652c7bf364bfa64064b682676495afe8648f8166647f185d6467c4b1643bcb12643589ab640e318463dc664c63d65d63638bcb0a634254ed633e846c630cc1896304566562fe4fc862c2dbfd629aac9e62915d78628dff0c6288ca3662703397626ee82d62630fda625fb24961f5c09961e393d961ad5a5b6199633c6174691e615f54986121ffa160e5074d60df8e6f60913a9b607e892b6070ebc760524606604338f9604334d86033e78f601f0c93601235f45ffd47f85ff763025ff1f0665fe6e6e4
  | 6, 14 => 0x6ddefcc36dda5ec46db822146d8bd4ec6d828dc86d2b11b26d13ab906d0892336cfeecdb6ce020e06cd9f4b06c4f49006c2814d66bca2ef06bc496fe6bb38ee36baceb596b80a6b16b7236d06b6579996b5ba5a86b4bdbc06b3254da6b18fcd36b15673a6b0e92386acb8ac86a96f6786a51b0296a4b07dc6a1d3b966a11d4646a0c89e869f200b369ef469569bf521969b4314e69a754d769995780697534116951cd956935906968c3667268bd3f06688ea9d4687e9135687437c0686a45076858f502684b261a6833f4b168166f536813567f67d2b18067bbcfd86768cb3267542b2d674d4df2674853db674109956732b570672d01cc67243b136718a584
  | 6, 15 => 0x75ba3c2675b0765075a76c3a759fbe6d7599fbc2758254c2757fea127553144e752a9aed74b2041f7447e5527446ee6574420e7974410c4a73f1f26773f1f0ea73cb027073b755de73a8733e73a5484873a09e0a73861908735d5bff733a260d73114db672cd03d672afd390729c8364728b46707281564c7275b5c6727057127266b21e725c5a2d7247d0be722cd1ce71f52df671d778d371cc713371c3adc371ac0f907167d63b714717507135788a70cb5ef370be075c70565af1704d2328702733177026a4b67021fbd96ffab5876ff03e916fc5d6636fc353656fc260496fba0a356f577bd06f53f1966f434d156eef21166ed965846dfce96c6df6530a
  | 6, 16 => 0x7e35b85d7e19b3317e050aab7dd7502b7dd631057db8a3807d6999657d5d4e897d504f137d370d857d3521fb7d00c8167ce858337cc755f67cb204d77cb1d1a97c3a39737c23c68c7c07fc297bf765667bde9db27bd08ab77b5e3e907b506fd77b0c15be7b0405a37aecf1c17adafec67ad601e67a4ed0b27a4229387a2ae7427a2360f27a0b477f79e884ff7960ac8f794e7baa7907413278cea3c078a4b60c787c25287855a13878490957783fa09b77d9f84377c0b9cb777d5935777c59367749853a772f819277133dc376cf861976ccd83976b337ae768176f6767fc3f9764b631e7634a67376244b0c7620d9db75ebdde275e6061675dcd57775cd8f66
  | 6, 17 => 0x86e3004086dce9bb867ce0f086229c5d861d8a128602c54d8601a45785ec493485b73f74852a7c478506263984df740184df39cb84de057c84b26fe58472cb398470526f8457dd74844ea7b4843f48ec83ff3c1183b534918383750b837afb38835da4d38338758a82fcd50682ed9a3b82d6571c82cc691e82865640825f570882582df88255320d8249247e82168d2981d8e03781bcd75681b5a09e819f81f98180a3e8816493d98151f4be814a0f6b81205ee981073200810252a180f52dfe809d82218072afbf803572fc8014894d8006dffd7feb15de7fe6bc2b7fba28d87fb108cb7f8f63ba7f3856a27f1803c67f0ca7ae7ef8698d7ecb957d7e863f96
  | 6, 18 => 0x8d73380f8d40dfab8cf5ae908cc24d618c9eb9a98c6645748c3b9f068c16bb3f8c1199e38c05080f8bf0b0d78bed85e18be8dba38bd521648bacf8b48ba6cd838b8b76018b6d45d08b68dee98b68b7b68b4d8a9e8b2b1afd8aceb8458aca8cd28a9f60008a9f430f8a8959b28a80a3408a37eba78a343b478a2872cb8a2530878a23defe8a05310a89bd03a78934d3db892a7a668926020a89139c8c8905058a88bf475788bd4e9f889245b98877311e886ee24f886df9358864773b884956538840d1d9883135b58822085e88036d4d87ffc53387fadb4487f06ab187a2f95b878f4a57878686e78765d08687659d588752edfc8723b39d871aeaaf870a39e1
  | 6, 19 => 0x94eb797294c489d294bd9338949ee1f094649014942e04ef9426db4b93b60d1d93716a2a93641407934b6f3193451e31932cb1b99313283792f7fb1f92b390e292a390a892917b79924eedca9209cee691de7b0e91de789591cbeb60916febaf916dcdb6916c85bd9151d39f914fc9709146b2d4914203c691356300912f056f90cdf0b4909dd7ea909c2ce9908f9956907a74d5904fc08c903fdc74902cac2c902235dc900b01e59003d3339001bed48fe955e58fce20a38fbc6f908f89445a8f6d2d8d8f27155b8f21860d8f2086628f1515d28ec141e48ebfa1028eb098a68e97a4ff8e89fa008e7ce40c8e6cf7dd8e25bdcb8e0279bf8dcd129f8d9b51e7
  | 6, 20 => 0x9b6396949b5d83f69b1f38389a92bf879a8494db9a5338359a420a779a07ed6399c8e18199a54ddc99934348998726c799454893993f93ea990507cd98ff27d998fa57c198f45c9d98c5d9dc98bfae2a98aced7a98ac17c698a9a45698a08e689880de4e984f1d9698367241982961c09807e41597f3fe0897c271aa9760415f975633629750f7ba974c8bbb97437d0c973b463d97348d9e971e14739711ee6c96c0ce0796bc75a696ac916196a5a0ef966bc4d59653a0bb963d6fc2961c00ab9616634095f5831195f0f0f495eaafc095d3552095c9b921958f6af2957ac23e9578e5c1956f503595668cc5954fc74a953d0d75953095cc9528a8f295215002
  | 6, 21 => 0xa4b97d01a49f9f11a4977c21a4875896a459d77ca4470ef7a3e855aea3b3bd6aa3a686d7a2e3e7eca2db35a4a2d5fbdba2a9d070a2869209a27c78e0a2209275a21d41f1a1c4a38da19aaeeda171ee6fa145a79aa11365d4a0f32e15a0cd8fffa02712c2a00bc0bba002510a9fd45e6d9fb6d0a99fa9b1759f834c819f74bc289f6bf1369f399f979f2a2e0a9f0c3b679eb07fe39e9917779e62079f9e105a449e0de6089dfb7ec59ddde4a49dbe25049db35b619d86dd349d823e5f9d69bf6e9d52e1579d4d8f379d35794b9d28a9aa9d28767c9d27d37d9d0893a99ce595d49caf30519c8bb0799c738bb29c06557a9be412859bdd201e9bc529e79b91c43e
  | 6, 22 => 0xabb64e6eab786a16ab087c5aaaf71750aad9b912aa2d4474aa2c7fceaa0e7879a9fc634aa9e45416a9d5dcb6a9cbddbca9a48359a9979c10a98a415fa986c50fa97da099a9495659a91e7c5ba8f9c56ba8e46a82a8db2695a8cec452a8c52d0da8b776aca8766a06a86c0463a82e3c32a823e441a8076183a7fb1289a7e86e84a7db9f2ca7a8cba9a7996183a750faada74d65bfa7402bfda7391c4fa72e2f5fa7275761a6b64172a6b40f0aa6b296d1a6a73267a617fd35a5d59cc1a5bf7563a5be277ea5b3f8fda58c2fe5a586a4e6a57f9221a568b28ba541ae18a50fe6b5a50c90e3a5010919a4ead9a6a4e6f742a4e60e66a4df9c5ca4d65e63a4d38857
  | 6, 23 => 0xb46a9230b457ac2eb43845b1b4218f70b40686c5b3ece837b3e48b38b3dad92ab3d2fd2bb3ab3601b381355eb3800767b31a357bb2fcac0fb2dcbe3db25f1accb248a6f9b22e519ab21bdb38b20fd6dfb1e05bb8b1c68c13b1563b22b12632a9b112d1bcb0d45261b0b497b9b085dac5b05ee0eeb046bd60afc5fafaaf8bbaa5af7a2840af3ea4e5af009ed3aed0c42aaeced79caec4eea5ae962dd4ae8418a5ae43b772ae1b8f93ae11f6baae0ac472adef3cafadd6f87aad9546d3ad7ecabaad54fc4fad4f7575ad4d82f6acf24c17acce6adeac7aa112ac635487ac515e29ac43c18dac22d016ac2116deac054cbfabfe4ab6abf98d2dabf23313abd1ca72
  | 6, 24 => 0xbcea3085bcc168acbcaa8a54bca7e6cfbca066bcbc5c9e7bbb9344f7bb69a65dbb15efcbbace8f4ebab5a457bab2167bba68ebcbba68d00eba5db8c6ba4e1ae6ba3dfd29ba37939aba09e81bba05fa9ab9f6c2c1b9dfe51ab9d5aae3b9c6c625b9a3fde7b99cb93cb970fc94b932b118b923924db915cd98b86b8877b860723ab853fe54b843a17cb83c4765b81c9c06b7ffbc90b7fea5c9b7f046b8b79f8e82b784616ab75b5db7b7547900b7331a79b6e269a8b6cebc14b6b996e1b6522288b625d094b5fb4cdfb5bc7b5ab5b83f51b5b1ca26b548be64b53f10cab52dd36db5234b8ab4faf66db4ee8ce8b4e4e2c8b4b4c2cdb49d7906b4883016b47d6dd6
  | 6, 25 => 0xc4c2deabc49ff672c49b647ac49b152fc4999bc2c4695477c4518414c441733ec401d3aac3d08adcc3cc50d2c38d12cec376940bc33f54e9c31a444ac3010892c2bc275dc2a7d97cc2894aaec269f597c252acbcc244a0e3c238e1ddc226b132c2125477c19da270c155fc66c109e077c0e1b54cc0cf1b6cc0bda2e7c0a68eb4c093aeaac0734fb0c06d1445bff10942bfe19f1cbfbf85dbbf3be04cbf19b31fbf10c048bf0e0fcabefc4ca3bed306cabecdc7c3becbe1cebe9b70cabe7e781cbe78a512be5d603ebe34d48ebe34c9d7bdeb0f97bde99272bde62241bdcaf761bdc9862abdc60a32bdad43a2bd9e7850bd880497bd7bdb4ebd5c3aa7bd1ea264
  | 6, 26 => 0xcdbdb488cd921d63cd7ea5d3cd5ba52bcd342c67cd2d2061cd1d3097cd14a0efcd1415cfcc2cc8d1cc1faa9ecc11cd5acb8cd648cb716e96cb56f506cb36eb97caf0d516caac5fc0caa75865caa52767ca8c13e6ca768f33ca6ff9d0ca61715ec9bf24a8c98d742ec97314a4c95b0f55c91db855c91c8ffac917ea96c9155a4ac8bc95dac8a5e75ac84e35cbc849636fc7eac2bbc7bccc92c7b99448c791691ac756fa31c7195db3c70e3ce8c70d2c3ec6cc563ec6a69a68c6361a36c61d720cc5f603c6c5e6a6bcc5e40ca4c5d05ce5c5aecc9bc5a10eb9c59e32cac59d39e8c56d5a1fc55cb339c5195ebac50e20f4c4f818f7c4eb5f49c4e010bdc4d7508b
  | 6, 27 => 0xd5710815d55f4066d557b959d52d886ad52cabf9d526c7bed509a645d4848afbd4683e24d3db8290d3b064c1d3ae3228d3406419d2fa5414d2ef5d91d2ad1fe8d29fc851d25afb77d24569e3d21de87cd20ac5e0d1f0a4f2d1e22b2cd1b9b018d192e7add17462e7d13f8310d12c31d0d12a1d96d1250e0ad1086eaad107f901d104c6bfd0ff53e2d0fd9281d0a75ff9d098c201d08351f3d06145d8cffd0b6dcfe76057cfe0bd01cfc706f5cfc0bdb8cf99e309cf8a4c08cf7af00acf46a469cf37c7dfcf0cd2a7cef53eedcec1e1d5ceb30203ce9de866ce99db76ce853c34ce68187cce51b5a5ce49f4c9ce46da03ce3e9c92cdfa07bfcdc45730cdc2df21
  | 6, 28 => 0xdd60eb97dd5822a9dd5423e4dd53887add38391bdd091a9bdcf65f7bdcf4c96cdcdb3feadcbcbfbbdcaf1398dc8d77f3dbed0874dbeb5971dbe04b30dbdb78dedbb410f6dbada215dba12a6cdb97fcc7db657eb1db48d195db303c9fdaec7c9ddacc043bdaae386ddaa49f69da976febda794da5da6eeecbda270f2eda216190d9f8bd70d9df6eb4d9777254d975ad84d9530fb2d9521e10d94d0915d9119119d8eb9d66d8bb8d49d8b46665d8537c37d807c374d7d13fa4d7a6bacdd7706210d714e24cd70574bbd6c0e2abd6a59dd7d6927b3bd68abdacd67d5215d6416573d6413f02d628af5ad6169a2bd5da6f5fd5c7386bd5bf6337d5a47840d57e704e
  | 6, 29 => 0xe4c828e7e4b81811e4ae2a13e44287ece432f9a3e42db610e41ed0a4e41a4f2ae40ae089e406db61e3dbdd98e3dab033e3be9f8ae3acf8bce39f6915e37f2930e34654cee31e7e4fe307b065e2f49d59e2f0ff60e2af86b0e27dc7bfe25dc2ede24ab630e2394c8ae22ade9be22676d4e1e8a0f2e1dfbda2e1cca139e1b0ec6ee190cff6e18b60e1e16c652ce15947abe14790c3e136c8f3e13447bae0e21503e0a36057e053340ae04c4019e042e37edfe810cddfd9a6b3df6aec42df321008df26f6abdf16e2f0df139509def079badeaec489deadc72dde9ad4b5de3e415fde2c4a3dde069c6dddf61264ddccbb59ddb8521adda924badda32940dd8f6551
  | 6, 30 => 0xee66bb09ee5ed7c4ee333cbbee2c81ccee2687f0ee075b1fee03d179ed9162dbed8222bded5f89aded08d471ecd2e958ecbd7b82ec530074ec224d2aec06e3c7ebf1725ceba23452eb8d48c3eb720f78eb28e89aeb1517f9eabc3cb5ea9aeb45ea95a7b2ea6be610ea4fba2aea1f3642ea0b7785e9fcc277e9f8e55ee9e52e42e9c0510ee9acd11be98e8f69e9475e4de910b18de8f99776e8eb3cb1e8ba681ce8b56b6be894c6f6e85f04a5e8457dafe7f26c21e7edacb3e7cd9f04e7cb4b19e7bdfbcbe7965837e7827e65e7800578e6bd360de6bc40c2e686da2be6676291e645f105e610f9a2e5efe1c4e5a9c9c7e574bf9ce541b910e532ced6e4de95fb
  | 6, 31 => 0xf812dd0cf7fd9f15f7f587aef7e613a2f7cc09e0f7bf9541f79dbb1df79a094ef7974364f78b871ff71d06d6f6e17f55f6cd3a67f69f542df6891439f67e0070f5d95b89f5aa9f47f5a92930f5a7743cf5036a60f49551d7f47d9263f45f60c0f44f7aa9f416d68ef3cc3383f39f0860f3660264f365579cf354282df34e46b2f323c4bbf322a839f2fc0b25f2ef04def2e6fb38f2baf216f27d862af27d00e0f2717246f23ab475f217a41af2015edef1e63184f19b4d4bf19546aef14fb42af105962af0d8f68ff09d89fff09bb9d0f04eb8d2eff74a55efe6b45aefc76035ef56a7b3ef3c6d16ef3886a8ef1d5d0deed5a9c8eed51196eebd7ed6ee9fcee0
  | 6, 32 => 0xfe8453fffe7dbbcdfe7d4140fe6d716efe52269afe381f5dfe24fcc1fdd3e6f9fda56fb1fda2d08dfda1a749fd9febcffd86d646fd7b0c6ffd6b6e3ffd59b9f1fd51e4bdfcdfa76dfca63195fc9f07b8fc8a108efc75f3a9fc4f18fafc495cb3fbddde87fbcfd930fbbca1fffb8a11d5fb87bd84fb6b3818fb632170fb39a5defb1f86a4faec18a3fae6c8c2faddb320fad61d92faaa32e7fa8c0fccfa629f43fa4df55efa30de8bfa2bc86ffa26c970fa093bebf9d66c4ff9c9b485f9bb2aa9f98af614f9624239f95958b3f923c680f906e46df905b447f8de43c6f8c3769ef8bab6e4f885d502f86e293bf86aae08f839e17ff8304e66f82262e4f81c625d
  | 6, 33 => 0xffdff38dffbce903ffb7a247ff5de535ff34a24cff0488a2ff034658fefcbf02fee28c4dfed4d303fecbfa09feb51ee1
  | 7, 0 => 0x2d183feb2c66de412ba0e59d2835f8ce27ff330126cd203e246b0ba3243e54b4242e517f242661d82318160b21c360112194e8c9212ac2e41facb8561f337dd01f1124c81c8c6d131bd883b61bb76bd819898e1c19756bba18e4d82f17e3da93175bcd9e1720d1bf160fcc4615f49f2e158fceae14f99a1c14de6d04137fdc2e12a2c9fe12550207117b9b0a11517b4b112d08c50f37dd2f0f1082c50d066b980ca19b180bf0396e0bde243f0ba2fd160b6c025409bd6021097b2278094cab3008df91c306fa6a9606f1a7aa069e79f606779f470639a9760628cfec060909e4058847cc057ad9f905616d1d05427a1e0447b54c03eda5ec0349ac30008b727d
  | 7, 1 => 0x4cf6d8ee4caa10e14c7768a74c178a704b82ce114a08bc2349ad0c0e49692ff54942554648f8b06447fb747d47971c9c460f7705456c5a9345512d7b42b403ca428384d8413b5f0540f974af40a89afb4058deb63ff40e363fe1c5723fd7d3593f84ea353f42ac8c3eeadb903e90d48d3e8882fa3d1f024d3c6da0a33c62f9e53c08d0233b576e793afeaca0384fac783815205b380f406737ba67653752c90a37397a4e369b90633645a90035fb084335d42d9433ffa97133ec86d5339b710d3321440533196ed132dabc3132cc106d321432e1316976a1315275c3312d15c83059e93d2ffa94c52f9f757d2f3d66202ece6e812e016b932d7d106b2d284676
  | 7, 2 => 0x71a722617199248070c9c8a670aa25dc708ba2837047c66a6fb56d036e3dbf6c6d6cc8776d0c0ef76cee0d7a6ce534486ccdcd166b6a5fa76b4aab856b2fc32c6b0cda836a6fe81768f4ceb268cf3d3667cd6ed167243b1366e558d166c97f40662cdfd164bfa6406451e801638da07f637a6c0262674b94624070e56199633c604660c65f4d2f345ec168625e850c2e5e57b49e5cd99eb85c83587a5ad8f3495a6022245929e4ca58da824558bf552d58a11c4f58808c99583c4bcf58310c38578aea2556bc4dd354ce01505494817d53e31fd3539d73c75303909051eabfb351d3815550cb257850ae33c7502e92735014fdb04fd121974f66dc0f4eccc690
  | 7, 3 => 0x915af28d8f977ff88ebfa1028e7b60388db76d598d9cd6c78d4355498b68b7b68aafbc5e8a37eba78a25308789f567b68945e20989202c7387fdaa9c875bfda4870a39e186db63a786b488f8855cdd6b853d32d185364b138387b1bc8355181c832394b5826826e8820e193782035668819395d981889d93816ad5498151f4be81454d01804e88cc7ffebd7f7fec20777f3856a27f380d357df55b907df175d97dd631057cf4cfdc7c8fff5c7c7d61477c62342f7c3a39737c1933297bde9db27b86ccb67b34c34d7a58c20d7a2ae742794e7baa7857196b7855a1387620d9db74b7e80b7436c2fc73740099735d5bff7261648671ef27c971d89de471bd70cc
  | 7, 4 => 0xb3515cf1b317d927b2fcac0fb2ce1606b0b497b9b0165ac6afab1719aee8949fae962dd4adb9fa1cad1d1118ac662464aba98c89ab477426ab05233caa585641aa0e7879a8640d78a848e060a82e3c32a6c6be5fa6c673b7a617fd35a568b28ba53a3b43a4f920a9a4ddf391a3f167cea3a686d7a37fac28a2db35a4a16a22aba0b0688b9f60e1949dfb7ec59db35b619d85706a9d84e4199d0893a99c21b0549befbffb9bc5e5059b6bd24e9b0231099a099c7098cdbe3e98cbe07998c5d9dc983672419774e46f96c12d4b96ac9161964cb5f7963188df9587ce599560f3aa953d0d7594d83cf59426db4b93eaa56c93e75aab934b6f3192f78934920c23b3
  | 7, 5 => 0xd4fed372d4bc95c9d491179fd42c471fd42991b3d3ae3228d3a56eb8d3975d0cd37ae575d34df61bd344bad9d2e049c2d2ad1fe8d1250e0acfe76057cfc0bdb8cf924670cf423319cf0cd2a7cec1e1d5cdb0a6fccd1415cfcc6d2730cc33711ecc0856b0cb56f506cb17515eca851d4cc9c5acbcc8dab24bc8bf8533c8a5e75ac7195db3c70e3ce8c70858adc6174aa0c5bbd83fc3f1ca22c2e989f0c2ce5cd8c1e0c77ec1d923f7c13068fdc095c867c066cd23bfeb6912bf0eb150bdcaf761bd1a7810bcaa8a54bc6664cebbbc499cb9e02942b9c6c625b942854cb8b5244fb817ab25b784616ab73e4428b6522288b623ab40b4d26842b469ededb37837a0
  | 7, 6 => 0xffba396cff45136cfe6d716efe68c6bdfdcc5a23fd811e5cfae0e8cefaa79ad1fa629f43fa30de8bfa0b22b5f93e1e1ff7ccf55ef75d2e2ff6a54d38f69f542df670dce5f5a92930f49551d7f3adac55f34f8eabf323c4bbef3886a8ee8098a7ee27fc4eed329c60ed2fdec6ed04d362eccb0e46ec8120f5ec19ac9ceb7fc965eaf55d81ea4fba2ae96d180ee947917be7e3654ce78a70b2e6bc1dcde6208924e5926511e35cd0e7e34654cee1e8a0f2e1ccd6d3e1995486df2a736fdf16e2f0df0398c0dee86ba8dd60eb97dc466ec9dc175a6adbed0874dbe19e49db303c9fda976febda56ce15da216190d8de0600d6bab829d628af5ad5fa3812
  | 8, 0 => 0xec19ac9cdb303c9fd37ae575578aea253f42ac8c2c66de4114de6d040bf0396e058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1906210100081300804006810a404000180a202000a201101000020388080068814402000080a202001886010100000000008002881440200400c42024298805181000123108080040908402c4340803026218001181000001204000062004404c43000a3020018807101000c4028809a82890060400000021000000005080144c4200c0a8068814602004008420142988011810000000000000001082000032084201
  | 1 => 0x10805100800060388040084182404004108120100192641010000a03880800420044020000084101000000488000090104808004090040400214c42020012002900800d10088040064014402000000a1020000403101000d020480400001002020034081202000a240101000c502880400000000020021080201001200710080081200804000301c404003100a201689880118100000018400008219240200410c9202
  | 2 => 0x1800310080090104804004290840400410c12026201407181000c90288040062080404003000a2010010a05101000c4008804006098040481310803020000403100800c8204804004281c40400310842020010a0110100000028404004098840400320022010010807100800c9008804006880c4040030084201000a207101000060288040040108402004108120268988051810000a03880400421924020024006201
  | 3 => 0x1a203100800c8018804006001440400300412010010840900800c0008804006290840200210c020100000010810001002880800608044020020406201001a201101000800188040068082404c40080a302001a00310131002038c09906201460400000021010010207100800d0200804004280c40400340412010000405100800c8324808000101c40200000811000002007100800c1028804006280440200204c4201
  | 4 => 0xa00710080081028808006080c4035131080302001920310080081018808006810a402003240a2026202007181000c90388080040814402002000a2010018a03100800c9018808004001c402003400a2020010801101000c9008808006210240400300022020008220101000d000880800030044020024402202000a00710100084028808004201c404002040e202000a005100800c9310809906200460400000c4102
  | 5 => 0x12201100800000184040000102202000008010200182621010000021440400680144020020006202000004208100010028804000001c20200000c0101000006288100000204408000001c20400000c1102000000308100000104408000019020200000c4101001020110100050008808006200c40400304842010010860900800c82148040040804402c42400e302000006008100080008804006490840200204c8201
  | 6 => 0x200808009003880800629804020032002202001200110100041008804002898040200144022010002007101000c50088080040004404003200a20200000628808004102880400649904020024002201001a240101000c4200808002081c402003240e2010000020081000c130080400628144040021402201000006408100000324404004001440400000c9102000002088080000304404004001c4040000085102
  | 7 => 0x3040e2010002205100800000144040042814402002140e201000a205101000c5038804006080440400104022020018205101000110288080068814404003040e202001a001100800c10188080020814404001040e202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x90909020b020c0b0502020a0109010202020807010601050503040203020100
  | 4, 1 => 0x5020913141312091202051207110e02100f05090e0d0801
  | 5, 0 => 0x261825011a0b0d241c02232221201f161e081d071c091b1a190b01181716150a
  | 5, 1 => 0xd3837023607351c343302320731302f0c2e2d2c012b2a070229280b16270202
  | 5, 2 => 0x4516290044024315024241082540023e3f023e023a3d3c293b3a083239260b01
  | 5, 3 => 0x9083a304d224c020a16354b070d4a000249210101223f47022147481a474746
  | 5, 4 => 0x152c5756081d55543c0b283a28530b5202010b0d3f0216022951011e504f3c4e
  | 5, 5 => 0x2f42012b252e4b5d32264b2c07290226085c5b5a16590229290a16580a080102
  | 5, 6 => 0x4b02070202200102171602022660535f0222025e3d3f17072f02012707290802
  | 5, 7 => 0x162965443a394464471a01014c3f1e221a08636202152f3a010f2f6108020b29
  | 5, 8 => 0x82b19011e0269683731071e1a07006735511609072b663118220b2215224427
  | 5, 9 => 0x6b394801021f0b30341f0232161f023c1f18311c2b0d0857022b025d27086a3d
  | 5, 10 => 0x4a1502315f02026c011e0d023a26010d020b4f02640a3402341a470102580239
  | 5, 11 => 0x290d0149460126011965710217074022266f1502706f08471c293e6f5d1d6e6d
  | 5, 12 => 0x2424c027526002274583a2d3673633636192632670935553f1d07081f070172
  | 5, 13 => 0xa241c0007082707050702190834643e1a470a37245874026708023916020246
  | 5, 14 => 0x21f5529010715020202074b5508780755020877361d02010876224c50554d31
  | 5, 15 => 0x4429427c7a1d02020140350b3a02281529023f5c642a2201197b7a4c37014f79
  | 5, 16 => 0x23f013b29023b7f0142023529421901717e07024202110a3022340d367d220a
  | 5, 17 => 0x1f2916025e5385845e29210716180783084b820208555211773a81021d4c2980
  | 5, 18 => 0x29163501453b0a0002670729290201022919021602865f1e4e42403907070201
  | 5, 19 => 0x284c010108016708010232072629875687167a3d2018213b640802022219026f
  | 5, 20 => 0x614c29021529377e0a1f646702580744427a158a16085f8944083d5365882600
  | 5, 21 => 0x298e1d8d58653022652e4407020d1801168c02782a0102163c63293542396c8b
  | 5, 22 => 0x1c320102186302020808017717401d1c8702191d1a442207011d010702020729
  | 5, 23 => 0x1d0732355d223a87080036292920360a0a8f350a483902020102470139085007
  | 5, 24 => 0x473192156f02910e4222580202781d3d30290263091526021e082621407e905e
  | 5, 25 => 0x21e0d3c5c1d016b7a085c221702945c011717639347173c0243474515020701
  | 5, 26 => 0x82997613a4e3a3240073c029601953022351665023529017164292707422b01
  | 5, 27 => 0x81e00660a0a08299a2907016f02022c991698952c02580a27362c880a3d0105
  | 5, 28 => 0x403c5e1c3208162f22340207800202152462220219020216342107470815169b
  | 5, 29 => 0x350702082b07079e9d820216221f9c3c028001232c160d0d0a01550d07168416
  | 5, 30 => 0x166f180a9f3d027e020934322a6564797a3d2202163a29022918213431024508
  | 5, 31 => 0x2b7ea317293a2520370a223f2019250247a2023767a12216171f3b3aa0081702
  | 5, 32 => 0x38a78ea57aa6020d0a6702021a021a0126025f1c4da50201a44b322958012920
  | 5, 33 => 0x202012c086c3a4740352c49a90a0215650d71312902a8187118650207077102
  | 5, 34 => 0xa02020d02025701080b070220010008072902aa56a951165802086701072208
  | 5, 35 => 0x22460b25021a155e07075f782c4c640a08071902020808ab2402292f46005863
  | 5, 36 => 0xd3b020244ac7e254949612202071625
  | 6, 0 => 0xaf6c02ae2d2958024b808080024e161f6c614e010702023f22773202300822ad
  | 6, 1 => 0xb4807777222202a32c3fb302027702b2771680160202296c160229b1b0026229
  | 6, 2 => 0x2b7084e303eb507300d02021607771c77b6b1225377640129076c4402b57129
  | 6, 3 => 0x47afb1b1020202afb91d0230303002024da34e6c4eb002b5b102380201b830b4
  | 6, 4 => 0x3829bb160229021faf773577bab20277b14eafafaf53b129af0202b50271464e
  | 6, 5 => 0xb4c0bf6c2d020280af1608be4e3aba166cb1bd643002024eb53f3888b5b1bc6c
  | 6, 6 => 0xc430b1020102260201adc3c202167729b4226c4029023a025301c16c02073816
  | 6, 7 => 0x30304e7716bd1607c7c6b1422db40147b1bdc56c8002b1be024e916cb1b102be
  | 6, 8 => 0x8263007166415290101382902c2b130bcb1803080c6adac9421c0306430c8b5
  | 6, 9 => 0x1630be74ca388c4bc7af022dbcc90202c70202bc0229b4af074e7729013902ad
  | 6, 10 => 0x64802902c402021777a32d921d02ad020202470229afac026ccb152908cb3002
  | 6, 11 => 0xaae02c41635776cc4c664b24eae026c294e08026c16af39b4ccaf070202ae3f
  | 6, 12 => 0x2c3c6b15802be3802293a5ac7b1ceb1027e75cd02af16160715af227a028002
  | 6, 13 => 0x6c0280d31c80084ebad2c6d1add001b1080202800202392977cf7e770702cb02
  | 6, 14 => 0x16c7293030c7adb102b50238b1c702a3b13008082c80c3969ab408160271022f
  | 6, 15 => 0x6c30c43016645329302916b5291598c07780b1297780adb016d3020229026cc7
  | 6, 16 => 0xbc6c1a80284e42be0216c0023e4e3a02bc77024e026c1630022229303b020230
  | 6, 17 => 0xbd53021a02d4024e2202bd084716b516020219028002cbb416b4081638841116
  | 6, 18 => 0xae80ac2d26bd0102020229d5388002c416804e023b02a340179e18afad168017
  | 6, 19 => 0x7777822e2d0077772ba22542077777b0070877388002c74e00020216ae160265
  | 6, 20 => 0x71c02ac020227d64e6c292cb1a326086cb580b1b4800216770867b4bd6c402d
  | 6, 21 => 0x839ad0216c0bd2d020a4e29c0020229d70242afc002b46cd17777021580af29
  | 6, 22 => 0x38024b22070835020180226c4d020202d90d0802020a1616d302c0d8c4020230
  | 6, 23 => 0xda464e02161539b2a329b1160107026c3a08acaf6f7a02c21a4a074ebc02be80
  | 6, 24 => 0xc04e714e77dbbd300202b5b51db147800202b2c30202b7291829020277026c42
  | 6, 25 => 0x2afc777b24e512b7702cb2cb5af770230070777b08eb302bc02022b470202ae
  | 6, 26 => 0x656f020777a33d6c020202ac772977b2ad082977af0702afb22202c2c0b10216
  | 6, 27 => 0xaf0b296502162916dcc3292902022902af0202af30026c25b00257770202076c
  | 6, 28 => 0x26296c0707ad6cb177b1071c02b46c3040c0ab64af0202a329021718add3b102
  | 6, 29 => 0x65b308afb34208ad29b50238be02bed3c707010a0267b1dd30021616b1010229
  | 6, 30 => 0x671bb507bcad02b1024e021625de30a3c2be29023f02b2293002d3b1ba303002
  | 6, 31 => 0x80dfb12dc3646c1ca302b56502cabc713017be3022290202bc80b108012f02b4
  | 6, 32 => 0xc4023807b5c4672d0116c6b1beb7dfb116c40d4e2230301630c0bc308016c002
  | 6, 33 => 0x280bdc44e29026c08161a303530afc6292716d91602292930c44e021608ba02
  | 6, 34 => 0x20b2216151802bc226b1629d16cd380ba7664803ab14e02a33802be2d806c07
  | 6, 35 => 0x6cc402b34e4eb5952955801602026c303802020a672db06c3002027702b13cd9
  | 6, 36 => 0x802bdb46c292502160202ce3802020215026c08af2b29bd0280b1026c470202
  | 6, 37 => 0x74e07adbe07acad7702383001afc4ad02294f02a3bc0202b5084e1fb1be4e29
  | 6, 38 => 0x31c2be2cae2f021d38292d29a30202822d4e025e012d30bc296cc00231801c1c
  | 6, 39 => 0xb108652d29ae167715021629b4080db1ac80023b4e02b5d1e0630816080bbe30
  | 6, 40 => 0xad02772230b2b30202c3026f2d4eb3802de1b0adc60a7702ca02c777163502b3
  | 6, 41 => 0x4e77c71902ad29bd0116e202670202b56c02b5c60202026c3a3a290229dfbc38
  | 6, 42 => 0x4755a322c2ca6c77291677ad774e02770242bc80c62f302f1565d34e07b04e80
  | 6, 43 => 0xa308afe577e42902b5b702d902b3389db4e3a3191667085f07c730be29022d90
  | 6, 44 => 0x1ab21ab21629710202a322160229a32529a302b4026cafb180ca2038020202bc
  | 6, 45 => 0xbdd102be8029adb5b11f29afad300b023829166c386ce7ba1580e64e164e0207
  | 6, 46 => 0xb5026c1602be4e300a270a0255026ca5be47293029b718b001b7187777b0020d
  | 6, 47 => 0x2977c307020222023002027780b1022b02be6c02d1020202bea3a316c2022d01
  | 6, 48 => 0xc702773802b10207302901c32d6c6c774e35024ca307422fc23ac01facb40816
  | 6, 49 => 0xd3722902024e30021d3bac22b4a82d3016afbbcbb1263e4e80306c0202782d4c
  | 6, 50 => 0xd9bec2b21ab173631607010277022930224602ad026c6c020229ba0de8020d29
  | 6, 51 => 0xb7024e18b0186c0229160802083802028002024e07b1afbc2929026fc71ed340
  | 6, 52 => 0xae6c02ae64d30822af02023830290b0280c322c229bc8038c0026c8002b16502
  | 6, 53 => 0xb52d3002301f80291601b5161602165f329b2b070238c402b5b1303816a3ba77
  | 6, 54 => 0xc216164e16b2e9161680026c6c160802bc4e0229293802b529bd294ebea32e02
  | 6, 55 => 0xb516ea02020228ad0230bd02b4012faf16024e4bb1c0bdb12930b50277168002
  | 6, 56 => 0x4e2a4e02be6f3eb407380255b13007290229013f30022d30166c772e4e070d02
  | 6, 57 => 0xb102023016b129b508c2b51ac7160202081635167716cbad16804e16bcbcb116
  | 6, 58 => 0x30c40267024ed302af020264be01eb08b47730b1302c168001020b166c021ac6
  | 6, 59 => 0x6c0216024e3e02027722161d16020778290202a129800a028002182930360277
  | 6, 60 => 0x216ba02aed3220246ba02304e3080b5b44e4ebc16023816167753c3acb43bc6
  | 6, 61 => 0x277b502070277028002074ec04ec7d3642d6c2bb402024e3e02021602290208
  | 6, 62 => 0x80290202024e020230552dec16384b0277632255801602022d5c29466ca34eb1
  | 6, 63 => 0xafb202ae160229eeb402c4b2166cedc66c02b1021616bd020816d3220d164e29
  | 6, 64 => 0x6c16c64702cabd1646308a15154ebe024e0702027777b277b0b102af6c38c02e
  | 6, 65 => 0x2e16022922397777b302be16b03bb56c08b5b017294b0177027d4eb0efbcadbc
  | 6, 66 => 0x202f038c23208c016af29af
  | 7, 0 => 0x2b102161602bdd3ba2916c2807777b302bd16d302ba16b429c4290202b0c702
  | 7, 1 => 0xba2929290216290202162d77b3c302bcb5b016be2916a3b2b129021616021629
  | 7, 2 => 0x1616c7d3c629bd2929b002c202381616290202a31602bda3aeb129021629d302
  | 7, 3 => 0x2929be29c3b329b502ae024ebe02b0adc0c402b21616308016161629b51616c2
  | 7, 4 => 0xb429290238c22916021602b1163016bd1602c0ba29c7adc3020229ae29b50202
  | 7, 5 => 0x29b1166c29b5b029c0adbe0229161629b22977290202af300238b40216292929
  | 7, 6 => 0x30021629022916024e161602c72916161616bc02b54e16300216ad02c34e02ae
  | 7, 7 => 0x161630162929290229b1290229c6b0800229290216384eb2b1162d167716c416
  | 7, 8 => 0x229167716b330ae2916b16cc44e29b52916020202c02929161616ad6c16bcc2
  | 7, 9 => 0x202b12d020202024e29a32d30290277b502af4e02c7296c29021602b502026c
  | 7, 10 => 0x20202afa33002c46c1616c00202c702292929bcc64e2916b1300277b3b4aec6
  | 7, 11 => 0x77771616290216c316022d02af16166c29164e2902161616161616b5b202806c
  | 7, 12 => 0x29af020216291602bcb42929301680b47702b3b1d30202ba2916c616c0026c29
  | 7, 13 => 0x2b229bc16022929163029020202026c29b11629168029a3adc41677162916
  | 8, 0 => 0x162916161629162929
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_11 roots_11 5 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 7 s ws hint
  | 2 => checkCutEntry dom_45 roots_45 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 130 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 128 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 130 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 (range_split z4_112 z4_128))))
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
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1184 : ∀ i, 1184 ≤ i → i < 1194 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 1184 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1194 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)) (range_split (range_split z5_208 z5_224) (range_split z5_240 (range_split z5_256 z5_272))))) (range_split (range_split (range_split (range_split z5_288 z5_304) (range_split z5_320 z5_336)) (range_split (range_split z5_352 z5_368) (range_split z5_384 (range_split z5_400 z5_416)))) (range_split (range_split (range_split z5_432 z5_448) (range_split z5_464 (range_split z5_480 z5_496))) (range_split (range_split z5_512 z5_528) (range_split z5_544 (range_split z5_560 z5_576)))))) (range_split (range_split (range_split (range_split (range_split z5_592 z5_608) (range_split z5_624 z5_640)) (range_split (range_split z5_656 z5_672) (range_split z5_688 (range_split z5_704 z5_720)))) (range_split (range_split (range_split z5_736 z5_752) (range_split z5_768 (range_split z5_784 z5_800))) (range_split (range_split z5_816 z5_832) (range_split z5_848 (range_split z5_864 z5_880))))) (range_split (range_split (range_split (range_split z5_896 z5_912) (range_split z5_928 z5_944)) (range_split (range_split z5_960 z5_976) (range_split z5_992 (range_split z5_1008 z5_1024)))) (range_split (range_split (range_split z5_1040 z5_1056) (range_split z5_1072 (range_split z5_1088 z5_1104))) (range_split (range_split z5_1120 z5_1136) (range_split z5_1152 (range_split z5_1168 z5_1184)))))))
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
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1600 : ∀ i, 1600 ≤ i → i < 1606 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 1600 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1606 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384))))) (range_split (range_split (range_split (range_split z6_400 (range_split z6_416 z6_432)) (range_split z6_448 (range_split z6_464 z6_480))) (range_split (range_split z6_496 (range_split z6_512 z6_528)) (range_split z6_544 (range_split z6_560 z6_576)))) (range_split (range_split (range_split z6_592 (range_split z6_608 z6_624)) (range_split z6_640 (range_split z6_656 z6_672))) (range_split (range_split z6_688 (range_split z6_704 z6_720)) (range_split (range_split z6_736 z6_752) (range_split z6_768 z6_784)))))) (range_split (range_split (range_split (range_split (range_split z6_800 (range_split z6_816 z6_832)) (range_split z6_848 (range_split z6_864 z6_880))) (range_split (range_split z6_896 (range_split z6_912 z6_928)) (range_split z6_944 (range_split z6_960 z6_976)))) (range_split (range_split (range_split z6_992 (range_split z6_1008 z6_1024)) (range_split z6_1040 (range_split z6_1056 z6_1072))) (range_split (range_split z6_1088 (range_split z6_1104 z6_1120)) (range_split (range_split z6_1136 z6_1152) (range_split z6_1168 z6_1184))))) (range_split (range_split (range_split (range_split z6_1200 (range_split z6_1216 z6_1232)) (range_split z6_1248 (range_split z6_1264 z6_1280))) (range_split (range_split z6_1296 (range_split z6_1312 z6_1328)) (range_split (range_split z6_1344 z6_1360) (range_split z6_1376 z6_1392)))) (range_split (range_split (range_split z6_1408 (range_split z6_1424 z6_1440)) (range_split z6_1456 (range_split z6_1472 z6_1488))) (range_split (range_split z6_1504 (range_split z6_1520 z6_1536)) (range_split (range_split z6_1552 z6_1568) (range_split z6_1584 z6_1600)))))))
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
private theorem z7_352 : ∀ i, 352 ≤ i → i < 362 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 352 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 362 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 24 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 24 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 10 := S_47.noCircuit

def isoMv_62 : List (Nat × Nat) := [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]
theorem low_62 : Lower dom_62 roots_62 goal_62 10 :=
  lower_iso isoMv_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_62

def target (x : Fin 6 → Bool) : Bool := (18442429543693169493 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [13, 12]⟩, ⟨.not, [10]⟩, ⟨.or, [15, 14]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_132775__k11_aux

theorem PEqualNP.Outside.V_meta_132775__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442429543693169493 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442429543693169493 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132775__k11_aux.upper, PEqualNP.Outside.V_meta_132775__k11_aux.lower⟩
