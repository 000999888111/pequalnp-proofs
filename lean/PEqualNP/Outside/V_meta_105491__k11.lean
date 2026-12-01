import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105491__k11_aux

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

def dom_108 : Nat := 0x1111000011110000111100001111
def goal_108 : Nat := 0xfffffffff000f000f000f00000000000fffffffff000f000f000f00000000000
def roots_108 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xfffffffff000f000fc00fc0000000000fffffffff000f000fc00fc0000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffffffaaaa0000cccc000000000000ffffffffaaaa0000cccc000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffffffff0f00000cccc000000000000fffffffff0f00000cccc000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffff0f0f000f000f00000000000fffffffff0f0f000f000f00000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffffffffafa0000cccc000000000000fffffffffafa0000cccc000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffaaaa0000cccccc0000000000ffffffffaaaa0000cccccc0000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffafaf000f000f00000000000fffffffffafaf000f000f00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffff0f0f000fcccfc0000000000fffffffff0f0f000fcccfc0000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffafaf000fcccfc0000000000fffffffffafaf000fcccfc0000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_108
def pairsG : List (Nat × Nat) := [(12, 44), (12, 76), (32, 96), (36, 44), (36, 100), (40, 44), (40, 104), (64, 96), (68, 76), (68, 100), (72, 76), (72, 104)]
def r1sG : List Nat := [12, 12, 32, 36, 36, 40, 40, 64, 68, 68, 72, 72]
def r2sG : List Nat := [44, 76, 96, 44, 100, 44, 104, 96, 76, 100, 76, 104]
def mpG : Nat := 0xfff
def pool6G : List Nat := [74921615830112]
def xsM : List Nat := roots_108.map (· &&& dom_108)
def goalM : Nat := goal_108 &&& dom_108
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xea931af3
  | 4, 0 => 0x4172534f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x11000000110000001100000011008080000080800000808000008084444000000000000444400000002000000020000000200000002001111000011110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 109 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6331b07c003f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b73bafd52bfd6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_108 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_108 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_108 == dom_108) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_108 goalM u ys) : RunD dom_108 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_108 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_108 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_108 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_108 roots_108 goal_108 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_108 goal_108 := by
    have h0 : isConstB dom_108 goal_108 = false := by decide +kernel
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

end S_108

theorem low_108 : Lower dom_108 roots_108 goal_108 5 := S_108.noCircuit

namespace S_110
def pairsG : List (Nat × Nat) := [(10, 42), (12, 44), (12, 76), (14, 46), (14, 78), (32, 96), (34, 42), (34, 98), (36, 44), (36, 100), (38, 46), (38, 102), (40, 42), (40, 44), (40, 104), (64, 96), (66, 98), (68, 76), (68, 100), (70, 78), (70, 102), (72, 76), (72, 104), (74, 78), (74, 106)]
def r1sG : List Nat := [10, 12, 12, 14, 14, 32, 34, 34, 36, 36, 38, 38, 40, 40, 40, 64, 66, 68, 68, 70, 70, 72, 72, 74, 74]
def r2sG : List Nat := [42, 44, 76, 46, 78, 96, 42, 98, 44, 100, 46, 102, 42, 44, 104, 96, 98, 76, 100, 78, 102, 76, 104, 78, 106]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [77129262574176, 81424663994444, 81528248623146, 44041841158700, 77026583797836, 74921649515104]
def xsM : List Nat := roots_110.map (· &&& dom_110)
def goalM : Nat := goal_110 &&& dom_110
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x414c716d
  | 5, 0 => 0xa59fed9b9894e44c88f9a07379f125725b7c8c252d1fbd0705ba5ed8
  | 6, 0 => 0xf4e039d6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa000088880000888954000001540000015400000154022220000222200002222000022220505000005050000050500000505aaaa000000000000aaaa0000000150000001500000015000000150028280000282800002828000028285555000055550000000000000000
  | 0, 1 => 0x555500005555a8a80000a8a80000a8a80000a8a9400000014000000140000001400002a8000002a8000002a8000002a8000000055550000000000005555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0xc3615536b10536a505315905615805361705365405
  | 6, 0, 0 => 0x361505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 111 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc66cf81c07f3219b3e1f0e1003ff0600007c3c1e3dff8000
  | 0, 1 => 0x7fffcf87ef80000783f1fc1ff801f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffef7efa9d57f3239b341d0e1aafff5ea8d57d7c5e3dffcab4
  | 0, 1 => 0x354bdf9fefaa894782b1540aa0014
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 4 => 1
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xcd279c36
  | 5, 0 => 0xf4e039d680fe88316ec57d0107b113aa
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_108 roots_108 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_110 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_110 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_110 goalM u ys) : RunD dom_110 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_110 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_110 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_110 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_110 roots_110 goal_110 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_110 goal_110 := by
    have h0 : isConstB dom_110 goal_110 = false := by decide +kernel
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

end S_110

theorem low_110 : Lower dom_110 roots_110 goal_110 7 := S_110.noCircuit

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

def isoMv_118 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_iso isoMv_118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115

def isoMv_124 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]
theorem low_124 : Lower dom_124 roots_124 goal_124 7 :=
  lower_iso isoMv_124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00aa00aa00aa00aa, 80, 81)] (by decide +kernel) (by decide +kernel) low_118

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000f000f000f000f00, 34, 42)] (by decide +kernel) (by decide +kernel) low_115

theorem low_125 : Lower dom_125 roots_125 goal_125 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222222222222222222222222222, 80, 81)] (by decide +kernel) (by decide +kernel) low_124

namespace S_126
def pairsG : List (Nat × Nat) := [(10, 42), (12, 44), (12, 76), (14, 46), (14, 78), (18, 50), (20, 84), (22, 54), (22, 86), (26, 58), (28, 60), (28, 92), (30, 62), (30, 94), (32, 96), (34, 42), (34, 50), (34, 98), (36, 44), (36, 100), (38, 46), (38, 54), (38, 102), (40, 42), (40, 44), (40, 104), (48, 50), (48, 112), (52, 54), (52, 60), (52, 116), (56, 58), (56, 60), (56, 120), (64, 96), (66, 98), (68, 76), (68, 84), (68, 100), (70, 78), (70, 86), (70, 102), (72, 76), (72, 104), (74, 78), (74, 106), (80, 84), (80, 112), (82, 86), (82, 114), (88, 92), (88, 120), (90, 94), (90, 122)]
def r1sG : List Nat := [10, 12, 12, 14, 14, 18, 20, 22, 22, 26, 28, 28, 30, 30, 32, 34, 34, 34, 36, 36, 38, 38, 38, 40, 40, 40, 48, 48, 52, 52, 52, 56, 56, 56, 64, 66, 68, 68, 68, 70, 70, 70, 72, 72, 74, 74, 80, 80, 82, 82, 88, 88, 90, 90]
def r2sG : List Nat := [42, 44, 76, 46, 78, 50, 84, 54, 86, 58, 60, 92, 62, 94, 96, 42, 50, 98, 44, 100, 46, 54, 102, 42, 44, 104, 50, 112, 54, 60, 116, 58, 60, 120, 96, 98, 76, 84, 100, 78, 86, 102, 76, 104, 78, 106, 84, 112, 86, 114, 92, 120, 94, 122]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [77095303798868, 61703015115308, 61736735616042, 99085837951052, 42169168846898, 96980869982816]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 2
  | 6 => 32
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xaed896b52f1cdca1
  | 6, 0 => 0xfdfd1678f77c9c79f61df846eb478e99e399ed5fcf097fc5c7524398c6f939bac5920f95affe837babe7c392a408a560a168237a93a27af190c14e078329b9df7541fa4074e3e6d46a47a9986806fd8b63a15aab5eb6f9ee5de930955a484c8b461d3bb43e3e1d822f2285752cc3c1982a39445f274367431733ae0d0114de3f
  | 7, 0 => 0xffa47019fb022fcecaad8994c9dcc0d1c4b9451aafb03a389f0900429ea5623e9629d1cc8a8e20287d93125077c76deb743552234900c2cb4121a49934e3af2317d70c3011fce60d
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa0141414141414141414001400140014002222222222222222222222222222222255555555000000005555555500000000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142aaaaa802aaaaa80222222002222220055555555555555550000000000000000
  | 0, 1 => 0x88888888aaaaaaaa88888888aaaaaaaa00000001555555540000000155555556aaaaaaaaaaaaaaaa22222222222222200550055005500550055005500550055000000aa000000aa000000aa000000ab55555555555555555555555400000002aaa80002aaa80002aaa80002aaa800055555555000000000000000000000000
  | 0, 2 => 0xa0a0a0a000000000a0a0a0a00000000155555555555555555401540154015402828282828282828282828280000000055555555505050500000000000000000aaaaaaaa000000008888888800000001515151515151515111111111111111100000000000000002aaaaaaaaaaaaaaa85050505050505050505050505050505
  | 0, 3 => 0xaaaaaaaaaa00aa00aa00aa00aa00aa0155555555555555554141414141414142828282828282828000000000000000000000000000000001111111111111111a0a0a000a0a0a000a0a0a000a0a0a00155555555555400015554000155540002aaaaaaaa8282828282828282828282855555555505050505555555550505050
  | 0, 4 => 0x155555555540154015555555554015402aa82aa82aa82aa82aa82aa82aa82aa855555555444444444444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x10718501440c20405
  | 6, 0, 0 => 0x44424308d61c3085380610758214061090d514061090c215461090c24c0624214c38061090c248064441c308561070c2340644424214c6243150380624308f380610908d30061030852c062890c21486
  | 6, 0, 1 => 0x44424315061090c280061090cd40061097c214061090c614061090de15d61090c23c061070c540061090c2700610915030064490c214e624308d38061070db140611a0c214061090d914066090d71406
  | 7, 0, 0 => 0x1090c214e01c01090c5400644424308501c4243085008710958308501e21090c2140760424308501c424309714071090c214075c0243085380610984308501c0444243085600424308d018a1090c214071090de08501c01070c21406
  | 7, 0, 1 => 0x1090c215001c01090853006
  | 8, 0, 0 => 0x1090c21406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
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
  | 0, 0 => 0xfff00ffe00fffc003f000003c1eccce2001cecee400003ffffc000f0f00e0e00f87c003f0707c3ddefff0000000cee7ffffc00000000
  | 0, 1 => 0xfffff001ceffffffffc00003ffffffff001cecee43c3fc7c7fc1e0000ff001ff0003fffffffffc000ff000ff000ff800000000000000
  | 0, 2 => 0x1c1f00003fffff83803e1f000fc1c1f00000003f00000000000000001ce0003333f80073b3b900000fffffffffffc0f8f83c221
  | 0, 3 => 0xf0f00e0e00f87fffffc707c3dde000fc00000000000003ff8c4c46000001c000f77bfc003fc003fe0000fc1c1f0f778003f3fffffdde
  | 0, 4 => 0x3c3c03fffffe1ff0ffcfcff0ff7f333880073b3b9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff6cffed6fffd557f1615c3d5eccce2253cecee6aaa4fffffd6abf0f24e8e52f87d557f1717c3ddefff6cb7ac6eff7ffffe4a4a6954
  | 0, 1 => 0xdddee253ceeff5555b000002954fffffb7befeff43c36c5c6b41e000093001290003fffffffffffffff048ff084ff82aaa4e4a4a4000
  | 0, 2 => 0x905c5f0522bfffffebdeff5f555fc5c5f0f77bffffe4a4a6954aaa93b7bef4aa7777f8d4fbbbfd000006d6d65aaeaa80e8e83c221
  | 0, 3 => 0xfafb7faf7bf87ffffff7b7e7dde555fc10120a55000001210404025556c5c4d0f77bfeb6ffe6b7fe0fffffdedf9f77bfffffffffffff
  | 0, 4 => 0x3ebedffffffebff5ffcfcff2ff7fbbbcedefbf3b9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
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
  | 5 => 1
  | 6 => 35
  | 7 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x11910354
  | 6, 0 => 0xf81ea8b7f2c6afefe378c031d5a02b4fd53f521ed0a2c794d09110b2b9965a73ae5a0ed7a419e3219e9c4e9197d82d708870eb7687a1985278a8109f7497ae4f70baa95f67d0031b672c3e165e9aa092567c29555204903b47d0e34d449e8a5c365b989033afad74321fc6b129bc4947233de51b1f376cbd1b5ec6e914e06d240bd32a630794ed700466d66f
  | 7, 0 => 0xef1d8f74dd5a9d66d37497c9ce630649ce5d6c26be7047f6a95904f9a6db6515a17fd5a89eb586be91edaff88ed503766b3ea21163fab46e635d6ed160b05f565f44859745cf79b544996c48407e18383b20f4e12faee1db2ebb9d352cdfff6127880699183a16db14e06d24112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x50085200
  | 6, 0 => 0x24200000284040042880000851000000c2000000000800030808008510000014202000084000003080000000000000000400044404000908000000000000000020000840000070808000000200000004000384000000000000000020000000000048404000000100011101000000000000000400090800000e100
  | 6, 1 => 0x8000000100085100
  | 7, 0 => 0x200000004000000000000001000000000000000000000010000000100000000000000040000000800000000000000400000004000000080000000000000000000000400000000000000100000000000000000000000000000020000000400000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 1 => checkCutEntry dom_110 roots_110 7 s ws hint
  | 2 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := (range_split z6_0 z6_16)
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
def pairsG : List (Nat × Nat) := [(10, 42), (11, 43), (12, 44), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (17, 81), (18, 50), (19, 51), (19, 83), (20, 84), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (25, 89), (26, 58), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 96), (33, 97), (34, 42), (34, 50), (34, 98), (35, 43), (35, 51), (35, 99), (36, 44), (36, 100), (37, 45), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 42), (40, 44), (40, 104), (41, 43), (41, 45), (41, 105), (48, 50), (48, 112), (49, 51), (49, 113), (52, 54), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (64, 96), (65, 81), (65, 97), (66, 98), (67, 83), (67, 99), (68, 76), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 76), (72, 104), (73, 77), (73, 89), (73, 105), (74, 78), (74, 106), (75, 79), (75, 91), (75, 107), (80, 81), (80, 84), (80, 112), (82, 83), (82, 86), (82, 114), (88, 89), (88, 92), (88, 120), (90, 91), (90, 94), (90, 122)]
def r1sG : List Nat := [10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 17, 18, 19, 19, 20, 21, 22, 22, 23, 23, 25, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 34, 34, 35, 35, 35, 36, 36, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 40, 41, 41, 41, 48, 48, 49, 49, 52, 52, 52, 53, 53, 53, 56, 56, 56, 57, 57, 57, 64, 65, 65, 66, 67, 67, 68, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 73, 73, 73, 74, 74, 75, 75, 75, 80, 80, 80, 82, 82, 82, 88, 88, 88, 90, 90, 90]
def r2sG : List Nat := [42, 43, 44, 76, 45, 77, 46, 78, 47, 79, 81, 50, 51, 83, 84, 85, 54, 86, 55, 87, 89, 58, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 96, 97, 42, 50, 98, 43, 51, 99, 44, 100, 45, 101, 46, 54, 102, 47, 55, 103, 42, 44, 104, 43, 45, 105, 50, 112, 51, 113, 54, 60, 116, 55, 61, 117, 58, 60, 120, 59, 61, 121, 96, 81, 97, 98, 83, 99, 76, 84, 100, 77, 85, 101, 78, 86, 102, 79, 87, 103, 76, 104, 77, 89, 105, 78, 106, 79, 91, 107, 81, 84, 112, 83, 86, 114, 89, 92, 120, 91, 94, 122]
def mpG : Nat := 0xffffffffffffffffffffffffffff
def pool6G : List Nat := [38728612850730, 78233354383968, 99262252797012, 61959723363680, 43015294116402, 78293616451665, 62806570052140, 82597477690444, 42168512368992, 78199126646860, 61736752459050, 62806570065964, 37770467486816, 82632071995434, 78199364070476, 43015361079858, 99124746739762, 99184638976084, 37624806059050, 43015294181426, 80509687180896, 38805553173600, 45248373600810, 43015293657132]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 80
  | 7 => 714
  | 8 => 465
  | 9 => 35
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xd0bca9ffcec634a3cc992fd2c8ba0071c665e1dbc53ab1d7c34a0c9cc2f20c77c1229f1bbbad4828baf70ee5b9ff4ad2b96108cfb8d209f4af7516bda89f4905a7632794a39213f7a14648fd9e5410939b6f5d5891eff30a896a180982eb176c790245a6789ab80a737c55e07148f67f6f8054d75d953507594311d458c1b4b24a219f004a04ab5d45dfce38438f24ff42faeed940de0f763ada5581343dad4b33dcda25331a16a12aabc54d2938349428bbb523272e7a4123f63e7d2340942821735bec206e01051f9c4af319487b191930adba19158eaf1909a46017f6bf5a13476bbd0fd13aff0f32bb140a0a612c0820230a044f42d70229d7b001c6b552
  | 6, 1 => 0xfee04a8dfc7cdb1bfbbd806af539a604f42767d3ea1b5f7de234567ae2006013e131d703dfcfd47cdf4548b4d95ed8c1d3ba42d4d29a0bffd2025e84d12d4ba0
  | 7, 0 => 0x1307e7a911925abc10f0ded710d0e74110c2f505107ee145106b68c21066cc86103c737d0ff81bd90fc78a690f7b6c2c0f6004aa0f22631f0e9dc66a0e6fa2b50e3a65150e262e370e150fb00d783e9d0d5877940d1c85c60c0f1ef80bfe21200bd989630b37ca880b30fd1d0ac3c2f00a35e04f0a305a71098f4acd0935c21c090bc3260891d3ec085e96e2080ed28007f0224907c8a35407bd204807b3f6a5079d593f07689f950747625607392e7e0703f3cf06d53432067e8d7006702c4b05a1098905936841055b9fab052e909a05018f9104c9b6e7047e33be046c56c7036ac18801d9bbc60184448501701e9d00e3454100bd337000a61875008cadbf
  | 7, 1 => 0x2757f5d6274327e326f79415265d7657260419142564635c251ff9a024d73bae24a7126b246cacb82409cb5223e7ab3f23daaaca237b0ade2378220f230a286422485010221de1df2169b057214a7dcd2115402d20ae55402014f6c6200418631ffdbfd21f83d1e61f732c101f3b8bc11ed15e401e22fe391e15127d1df8bd821c71e4881bf5e1041bd8fca61a8ed1bd1a8af6b41a5ba0ae1a42a17d1a3cd7d119edad7f19a027c11946ae2318b82046185335d217f82e6017ac9467179f56e0175f864b174d791117496375170455be16d7bf3216aed34e16ac241d165248d915e1007b15c963171580982314e9bf2213fc2c5113870ab21380f38d133f340b
  | 7, 2 => 0x3ec585cf3e9e3d9f3e0eeced3cdabede3c2e3a943c09677a3bdfaa3d3985848b395d73d2390016c838e0563c36c2c61036b585e2365c1b0335fecd0835d323af35ad2d6435513a7f3550415f347ab70e3375498132efd1de32988ce5328181fc32385ea93155d2c031400f6730fdd95130c187483037f1332f6a5a242f54374e2f3496002f0107c52ea2529b2e62bb862e5863012d62ead42d13142b2cdf62d82cc663a72c8965cb2c6000622c2992942c09cb8b2b51879f2adb17f52aaf75172a838c252a1133ed29ffda8d29e3487529c92c4f29aa786a299da084296c0c4f290b1ed12904cf2528e7344628da5ab32891d3652831dca6282aaa3b27c49a3a
  | 7, 3 => 0x5428944e53d021ab530a146a52f73cc452f406805283bea751f3d5ae51bceae651bb169f5149e0dc5127d9685000f1064f7a0c0e4f69438b4e0917f54deb255e4db334394d974eeb4d7ce0cc4d6c88044d32f97f4c83a5fa4bc468224bbb31544b6671c54b526d134b4d97c54afb74aa498c6bec4966a7df496638ed491384b748f312d6488aaf3a4852973348471d164842a79c483633aa48171bd14800f8fb47d4fca946eb99b446dbfe32463433174575c7ca442856a043929960438943f4436df6ca434e2aa44343825842a4fdf2429a14d5428bfec14283469f4282088a426d23c9426384a34234e40241ee1c4e412de94d4058f17e3ffb2f713f8ec769
  | 7, 4 => 0x6e6c0d696dd47e7a6cf2899a6c27a52b6c0e6cfc6beebc066b34f9f16b1de3326acca3e36a8e92806861f12768196025678286006747949566e94840666ff89a6622f0a965f897a06566451d64e4a61b64271bc163d7187c63a10d95637cb39063686534630a18df62f2ad8e62d50a1d6204a61d61e7721760c2b5c860a14ba55fa1511e5f57bf115f4c0a025f24d4995e0842b65de5ef405d9a97c35d36b9835bf9ce315bde2c915b3c467f5b2f385c5b21f82e5b0e71645a9addfb5a11f8265a0cd13059ed6ff659cac03a59b96e7759091d725843081a57b3b768570331b856bc9d1656b3e7e056875f765648d1e2556ef3b35566d9d954adaf955462dc16
  | 7, 5 => 0x880948ff87f5ddf0875cc5a7875bae16861c2e0f849c6bf6847892e4845e76be83fff40483ad5b258395fa12833ce7a0828287ca822613d181e5b6b781c5efae81b98ef281a40185818059ba812d509d806b993a802f8b5e7f570ff07ee6df907ebd748f7eb5b3787ea358697e0913087db005917dadb6747da77efb7d0d2faf7cff4c067c09507f7ba056887b643d287b35e3317b20877f7b205a2c7a82de5e796f7775790245a6786ac26e777a858476db9df97570a549754e146e74cdec9b74c24d2f73dba243728b6a4471f0a60171bb68617170b8117151c986713c407e70d40c7e70cca9527098fe7f708c04e070607915705a60a2703d20ac6e93a462
  | 7, 6 => 0x9f5e7f6d9ef1b5419e9a6f8f9e5494c79e40d3f99e2701e89e0341399dd8ccc79d5e80fc9d1cd3b69d12b76f9d0baa739caf28c39c9822559c6159889b92527f9b875ffd9b11dea19b0e5f319a8db0ae99890587984822e4981dae7297c0d07d97202e2096c8486896c38503960ed4269316a5b6929e2b77924b5e8d91e919b991d10b0191bbdcff917a4b4e910866ae90fb7e4b90faa97290f0952e90b53a49909417779063591e8fe80ac78f89be728f156fc48ef38f198ebddac68e8552348dc931fe8d5449188d3c171e8c85d2718c7551018c24ff4b8be6761c8bbaf12b8ba4d5568ad8f9228a87e8498a36db3189f3052f88f805f5883da61f880cee86
  | 7, 7 => 0xb55bb435b54488cab5371cfab530286ab51290e2b50ca888b3dc40a1b32dd002b3199e44b2e2f42eb2c32d25b20a6775b13fee63b0de1c51b0b93c27afe89d7eafa095e0af9c5338af750a15aeb1f0d4ae86b496adcaebecace5c93aacbb7031ac82173dac65e7a8ab22fdfcaa346c78aa1d5a1ca9f54c86a9e134e3a884c648a868787fa83e9595a82b1c4ca7a959eca70604ffa6eefa16a6b7216ca6971700a626013ea5ecd2b1a56f79faa5414124a4dddfcfa49337c9a30fcab5a2d7f20ba2ccd645a2c9a55ca2a366f8a26a4718a2263023a1f04adca1808c45a0a7792fa090027ba0801229a05f3204a03f6afba00950c0a000b1c99fc25e919f7181e0
  | 7, 8 => 0xcaf61bb6c99c7949c9911ba5c96a27d9c95440f8c945605bc8c84686c8a88f48c811f812c7acca24c7778c84c72e71cbc67ed741c608ab1ac5d810bac5687563c56630fac55a2a10c537b917c5321e52c4fbddbbc3376a2fc3246cf4c2ad4645c2a30e25c1e36010c1dcdf04c1d96180c1894602c17e92afc11b9b0fc0f11e14c0c99b53c0b3447cbffe1095bffa0792bf964b49bf7ad17dbf40bc43be14056cbdb68c8dbd816734bd4bc386bcf52ed7bcb49530bc8a20bebc7cbc86bc464da1bc315068bc21c0afbbc40b66bbc3745abb34bab4bb25edd0bace1b3bbaa00935ba8d4357b77241e9b754e947b6d3c395b6c19e31b5e996d6b5a3bbd3b574d8fa
  | 7, 9 => 0xe08e32fbe02fe6a6dfc005fcdf58acbddf0681a5dec6529ade8a0d08de50faa1de02c034dd17d239dc203b73dc198727dbb721d9db357291db2e107ddb158bf6dae8fa02d9c529f5d9b4fd8bd9521e35d8b711f5d80e85afd7fe70a0d7cfe505d7626a25d72631afd69cffafd682427ad5fe0f03d50076bdd4be3b28d4550fcad43ee6d4d40d082cd3e51f19d3e17c61d3c5372bd39f0defd295f810d28a48fcd27dc9bcd240b5b8d144a0a0d0f9b3c2d0a2f2ecd045cd86d0100f4bcfcce651cfc95142cf8f7048cf765337cf57979ecf007eb0ceb75b5dce4da72fce26e691cdbd0c68cd2dcdf1cc669e25cbaf31f0cb84bd7ecb37e1d1cb214f4fcb03894c
  | 7, 10 => 0xfb7aca63fb5e3d05fb44f4a7fa06cc4ff9f3480af9b12052f9807218f8e643b8f8e60afef8b68fc1f874c9fbf85763bff7fd7f57f7bb82e7f7ae3510f7a0f4e2f68800fcf5ef30d3f5331345f5086a92f4dc82a0f4cad83af4959a9af48dc47df47c8197f44badfaf417d57ff2967310f1e5d68df1b5788ff0d903fbee573222ee0f2c2aee08eb95edc8dd90edc280a3edb4ffc6edb1d2a7ebfa5a3aeb477ce2eae07d5beab89a10ea381830ea010cc7e9d2a346e9d08f45e8f75c4ae8b96856e8975068e7d97a98e72f4d8be7014dfae6503b9ae5f107d1e5abbc3ae592816be485ba91e4205b86e3d48edae35afae6e1e899f6e1db59c8e1923675e0951d45
  | 7, 11 => 0xff2c0fadff0e9892fd84175bfd7f85defc821ce0fc792c06fc6a6169fbe22561fbc92630fb914d86
  | 8, 0 => 0x2a65718628e43b1e28c7ba9327dc96a026bb185826516308263c19f42603f20d25cf8ed225b8ea7e25050bbd24582c8423d4433c22643afd223364cd212b630320d53b2f20d44a152073dbac1f1de2f31ee09f861d6cc1251cf51ab41c4397801b3c369e1a80a4a91a69146e1a512f1a19056fde17beeb92179e9253175364fb166078f41634e8be15ecdf7b15c9f8f414e4c638144d75e4143b447a13e03d4013b0aa6913525e1412034bf41134d98b10cf47f7100673930ea2ab780e5087eb0c7be21b0c5d09e50a1fa6d609de22d109362f25090539cd07778738072f7f9a0703f3cf0681adb4039fa6b502b1e7b60207384501701e9d01203cb500672439
  | 8, 1 => 0x4fd261444ef8d9b44d7b386b4d6518eb4d2c78994bda97b44bc1e32f4b9cd3284b8cf7014b7de22049d14abc4974c04748c49ed0485d3356479eb2bf4747e7a84729fcca462a81b7454ab35b451c491b438943f4435eeaeb4210a9cf41ee0164416b83fa4129e34b40bb73743fb6052e3fa2db913ea9d6383e8e344a3e70b6583c72e43a3c47a3c83b6409d338fa1ff638b598033842a06a382406ff379bce5137933a553758d8c136703f89360b263134f2412834a6bbf3348ca9593415ef4933af252d32c6f1313271372f316461b031604e143158e5f72fed1c872eeb9d9e2ecb0af82e5ad0f42de250752d9095e52d137bb42b61d0852b1fd4852a68cb13
  | 8, 2 => 0x6dc9ac696d7021b16ccba2d86bc50eb06ba5f3e66aad1ab569f7689d6990f250698745fb69214476679d2e7c66a00faf6633c4bb65c297b665a3f96a655ad617648b31c76256236e6252acaa61c4ca0961aab76f619d587e61437d3a60de9ed75ffebdc45fe8db155fdbcaf95fbbd8765f4c0a025f42f66a5f2c42f95e76f40d5e39d9dc5e10b92b5df314645dd1ec855d220a4f5cf92bd15ccd19515c2d37a15c09abb45b104e755aec5f875ad63cb15abc8ed05a659f515a3189ca595bcad858afec955886daca56bc14ea569d824c54faa4b65464510053580fea5320374052f4ce4052c743405259d3f651b693ab5193eedc5184b1505148bef54fd86023
  | 8, 3 => 0x8cf9d90f8ca08ee28c2c63ac8bf8ef468b313f378af699a08a59084f8a31c07588895147887fc317873a781287229b2986f6d09986b12f5d869920c38679d8ee863e8dca846c584a84554d61843c1303841082cd8379858d8335bccb82912c5381825f16817a4a49815e91d780761e007fdacc907f4e6f717ee6df907e66cd0b7e439ce07e29b6107dbe67387caee35a7c9d6db97bf5a68f7b6994847b4f81ea7a915ed17a4a86af79fe75a0796de2c778bbf1df781bbe8877d546257761408c771805597656ba3b75ae762f7432ac4a741e585273d65445739aba4d737e3fee71d18b3770253891700d6a296f96aa0c6e9f6f316deb298d6ddf9bf86ddf391b
  | 8, 4 => 0xafdf0f0daea6f46eae0204a9acf5c393ac857047aba938e9ab8d39dcaae6729eaaab0016aa2928b5a990779ba8836763a7451c10a6ca2c42a69ea38aa6132c8fa5131d6fa4dddfcfa44f8f04a35d48d6a2dc573ea22ad984a1227608a0580e3aa01ea3699fdffdca9e80c2f39e57715f9ddc40279d7dd3be9d74f3089d4346a79c8471599b2729919a24df759a1ae87b99f35381999d40fd99563c299953801d9856c76d980b978697a08bf09749932f973ed5bb971b78fa971576b396bfd52d961097e3943c37c093ef512a936e5d7d924c0e4492251e76913ca0a890bb5efa9016997d8fb8059a8f76f72b8e9eb3de8e446f9c8e2a5d028d7050208d2ca4e5
  | 8, 5 => 0xd2ef3c3dd220727dd157a9bfd134612bcf83d0f6cf7e006acf2a06eacee4c0d7cdfdc547cd1d64afcb9ed109cb82b72ccaa8a944ca30b375c9c2ec3ac9a9074bc95ae30ec93813c2c8056c20c78ef939c74fc98cc6fce2b0c57e8c6bc4c3a943c3b68ee5c39c7c4bc397ce49c3951c46c24a4dcbc2054b3fc1162fb5c068b8e9c01f313fbfa849dfbe9151c1bdfb7090bcfc50b1bcfa3e40bceb6dddbca76cc7bc234ea6ba7e2584b9797ea2b94a71c2b816bc4ab7f3667ab7687b7fb7304f88b6ec6992b6e81122b6b87180b574d8fab4c678f3b3a73663b38bd90ab36f1e86b2f97e81b2eae545b2de2e72b270e6dfb1b9b89cb1835a13b12b8a76b0ba412e
  | 8, 6 => 0xf589f083f4e5aef1f4d26aa8f4abbd70f43e127df43ab31cf2d80fa1f2b86089f2301733f1551f9cf06e3af4efd70c9eefac982cef463ff4eeeb9debeee682d4ee573222ec06ed34eb9a0147eb96dffceb6e52dfeb5d2db6e8975068e86b9dcae8083267e6c9add1e6b6c017e5ca1755e548998ee5439b84e4fa4eb6e4ee52bee3e7eb29e3db6be9e37423f2e267e2dce05891e7dffc3c88dff6d8e6df333469df3041e7deea97d0ded08536dd836026dd2676c2dcdb46dbdc3c4b8bdb9cc1d4dacbd15ada67937eda117184d980a4dad94878acd92f797bd909a4cbd76b586dd7575791d744e4e4d64c5e49d6324223d4f48d21d4950c5cd33a43c5d303e22a
  | 8, 7 => 0xff350b83fea82cddfe1aa226fcfd74c7fc53be82fc481500fbd7cab9fba678c4fb8c9ad2fa3b72c5f9073b8ff88aecd1f81e769cf7e6fda7f7705476f5fca222f5d284e5
  | 9, 0 => 0xf7e6f7f4f1b3c92fe0183b01ddcd7784d54d50f2cd3d5fe9c56e85b2b777c4cfb398956eac905a35aa83b7faa4f402a5904481bd867a875885e9baae7be7163e6992b6f74d8b8bdc475dbbe84328eb013d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe419d93785158a5a4a120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555555553333333377777777ffffffffffffffff0000000000000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff000000000000000000000000
  | 0, 1 => 0xffff0000ffff0000ffff0000fffffc00fc00fc00fc00fc00fc00fc00fc00ffff0000ffff0000cccc0000cccc0000ffffffffaaaaaaaacccccccc888888880f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 2 => 0xffffffff00000000fcccfccc00000000ffffffffffffffffccccccccccccccccff00ff0000ff00ffff00ff0000ff00ffccccccccc0c0c0c0ccccccccc0c0c0c0fffffffffafafafa0000000000000000ffff0000fafa0000ffff0000fafa0000ffffffff00000000ff00ff0000000000ffffffffffffffffcccccccc00000000
  | 0, 3 => 0xff00ff00f000f000ff00ff00f000f00000000000ffffffff00000000ffffffffff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ffffffff00000000cccccccc00000000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0fffffffffefefefeccccccccccccccccffffffffaaaaaaaa0000000000000000
  | 0, 4 => 0xffffffffffffffffff00ff00ff00ff00ffccffccff00ff00cccccccc00000000cccccccc55555555cccccccc55555555f000f000f000f000f000f000f000f000cccccc00cccccc00cccccc00cccccc00fcccfcccf000f000fcccfcccf000f000fafafafafafafafafafafafafafafafaffffffffaaaaaaaacccccccc00000000
  | 0, 5 => 0xfffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000ffffffff00000000fcfcfcfc00000000ffffffffffffffffcccccccc8888888800000000ffffffffffffffff00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0fafafafafafafafa0000000000000000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f
  | 0, 6 => 0xff00ff0000000000ff00ff0000000000ffffffffff00ff00cccccccccc00cc00fcfcfcfcf0f0f0f0fcccfcccf000f000fffffffffafafafaffffffff00000000ffffff00ffff0000cccccc00cccc00000000000005050505fffffffffffffffff0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0fffffffffafafafaccccccccc8c8c8c8
  | 0, 7 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000ffffffffffffffffff00ff0000000000ccccccccc8c8c8c8ccccccccc8c8c8c8ffffffffffff0000ffff0000ffff0000ff00ff00ff00ff0000ff00ff00ff00fffefefefefafafafacccccccc0000000000ff00ff00ff00ff00ff00ff00ff00fffffffffff0f0f0f0ccccccccc0c0c0c0
  | 0, 8 => 0xfffffffff0f0f0f0fcfcfcfcf0f0f0f0ff00ff00ff00ff00ff00ff00cc00cc00f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffffffff00ff00ff00ff00ff00ff0033333333333333333333333333333333ffffffff00000000ffccffcc00000000ff00ff00ff00ff00cc00cc00cc00cc000000000000000000ffffffffffffffff
  | 0, 9 => 0xfffffffffafafafaf0f0f0f0f0f0f0f0ff00ff00fa00fa00ff00ff00fa00fa00cccccccc88888888cccccccc88888888f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffffffffaaaaaaaaf0f0f0f0a0a0a0a0f0f0f0f0f0f0f0f00000000000000000ffffffff0000000000000000fffffffffcccfc00fcccfc00fcccfc00fcccfc00
  | 0, 10 => 0xfafafafa00000000fafafafa00000000cccccccccccccccccccccccc00000000ffffffffaaaaaaaaffffffffaaaaaaaafffffffffffffffff0f0f0f0f0f0f0f005050505050505050505050505050505ffffffffffffffffffffffff00000000fafa0000fafa0000ffff0000ffff0000cccccccc00000000cccccccc00000000
  | 0, 11 => 0xffffffffccccccccccccccccccccccccffffffffffffccccccccccccccccccccfff0fff0fff0fff0fff0fff0fff0fff0000000ff0000ffff000000ff0000fffffafafafaaaaaaaaa0000000000000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaaffccffccffccffcc0000000000000000fffffffffafafafafffffffffafafafa
  | 0, 12 => 0xccccccccffffffffccccccccffffffffff00ff00ff00ff000000000000000000ffff0000ffff0000ffff0000cccc0000fffffafaaaaaaaaafffffafaaaaaaaaa0000000000000000ccccccccccccccccffffffffff00ff00ffffffffff00ff0000000000000000003333333333333333fffffffffafafafafafafafafafafafa
  | 0, 13 => 0xf0f0f000f0f0f000f0f0f000f0f0f0000000000055555555fffffffffffffffffafafafafafafafafafafafa00000000ffffffffffffffffccccccccffffffffccccccccccccccccccccccccffffffff00000000555555550000000055555555ffffff00ffff0000ffffff00ffff000033333333333300003333333333330000
  | 0, 14 => 0xfcccfcccfcccfcccfcccfcccfcccfcccfffffffff0f0f0f00000000000000000ffffff00ffffff00ffffff00ffffff00fffff000fffff000fffff000fffff000bbbbbbbbaaaaaaaabbbbbbbbaaaaaaaa33333333000000003333333300000000fafafafafafafafaeaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaaffffffffffffffff
  | 0, 15 => 0xffffffffffff00000000000000000000fafafafafafa0000fafafafafafa0000f000f000f000f000ff00ff00ff00ff00fafafafaaaaaaaaafafafafaaaaaaaaaffffffff00000000f0f0f0f0000000000f0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f0f0f0f0f0f000f000f000f000faaafaaafaaafaaafaaafaaafaaafaaa
  | 1, 0 => 0xffffffff00000000ffff00000000000000000000ffffffffffffffffffffffff0505050505050505fffffffffffffffffffffffffffff0f00000000000000000ffffffffaaaaaaaaffaaffaaaaaaaaaacccccccccc00cc00cccccccccc00cc0005050505050505050000000000000000ffffffffffffffffffff0000ffff0000
  | 1, 1 => 0xcccccccccccc0000cccccccccccc0000aaaaaaaaaaaaaaaaffffffffaaaaaaaa03330333033303330333033303330333c0c0c0c0c0c0c0c0cccccccccccccccc8888888888888888cccccccccccccccc03030303030303033333333333333333ffffffff00000000ffffff0000000000ffffffffffff0000ffffffffffff0000
  | 1, 2 => 0xfafafafafafafafaffffffffffffffff05050505555555550505050555555555ccccccccddddddddccccccccddddddddfffffffffffffffffcfcfcfcfcfcfcfccfcfcfcfcfcfcfcfccccccccccccccccffccffccffccffccccccccccccccccccf0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0
  | 1, 3 => 0xaaffaaffaaaaaaaaaaffaaffaaaaaaaa0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0affffff0000000000ffffff0000000000fffffffffafafafaaaaaaaaaaaaaaaaafcfcfcfcfcfcfcfcccccccccccccccccffffffffffffffffffffffffcccccccc000000000000000000ff00ff00ff00fffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 1, 4 => 0xffffffffaaaaaaaaeeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaaaaffaaffaaffaaffffff0000ffff0000ffff3333ffff333300000fff00000fff00000fff00000fff000000000f0f0f0f0f0f0f0f0f0f0f0ffafafafafafafafafafa0000fafa0000fafafafafafafafaaaaaaaaaaaaaaaaacccc0000ffff0000cccc0000ffff0000
  | 1, 5 => 0xff00ff00ff00ff00ff00ffffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaafafafafaaaaaaaaaccffccffccffccffcccccccccccccccc00000000555555555555555555555555000000000000ffff0000ffff0000ffffccccccccccffccffccccccccccffccffffffffaaaaaaaaaaffffffaaaaaaaaaa
  | 1, 6 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaa3333330033333300333333003333330000fc00fc00fc00fc00fc00fc00fc00fcffffff00aaaaaa00ffffff00aaaaaa00fcfcfcfcf0f0f0f0cccccccc00000000ffffffffffaaffaaffffffffffaaffaaff00ff00aa00aa00ff00ff00aa00aa00fcfcfcfc00000000cccccccc00000000
  | 1, 7 => 0xf000f000f0f0f0f0f000f000f0f0f0f0ffffff00ffffff00cccccc00cccccc00cccccc00cccc0000cccccc00cccc0000ffeeffeeaaaaaaaaffeeffeeaaaaaaaaffff0000ffff0000ffffff00ffffff00fafafafafafafafac8c8c8c8c8c8c8c8fafafafafafafafafa00fa00fa00fa00aaaaafafaaaaafafaaaaafafaaaaafaf
  | 1, 8 => 0xffffffff33333333ffffffff0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccff000000000000000000000000ffffffffffff3333ffff0000ffff3333ffff0000afafafafaaaaaaaaafafafafaaaaaaaa
  | 1, 9 => 0xffffffffff00ff000000000000000000ccccccccfcfcfcfcccccccccfcfcfcfcf0fff0fff0f0f0f0f0fff0fff0f0f0f0ffffffffaaaaaaaaff00ff00aa00aa0000000000fafafafa00000000fafafafafffffffffffffffffcccfcccfcccfcccaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbaaaaaaffaaaaaaffaaaaaaffaaaaaaff
  | 1, 10 => 0xf0f0f0f000000000f0f0f0faaaaaaaaaaaaaaaafafafafafafafafaf0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0ff00330033003300333333333333333333fffffcfcfffffcfcccccccccccccccccff0fff0fff0fff0fff00ff00ff00ff00ffff0000ffff0000ffcc0000ffcc0000
  | 1, 11 => 0xffffff00ffffff000000000000000000ffffffffeeeeeeeeccccccccccccccccffccffcc00000000cccccccc000000003333333333003300333333333300330000000000000000003333333300000000cccccccc00000000ccccccccccccccccffff0000ffff0000ffff0000ffffffff05050505050505055555555555555555
  | 1, 12 => 0xfffff0f0aaaaa0a0fffff0f0aaaaa0a0f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0cccccccccfcfcfcfcccccccccfcfcfcf00000000555555550000000000000000fefefefeaaaaaaaafefefefeaaaaaaaa00ff00ff00f000f000ff00ff00f000f0fcccfccc00000000fcccfccc000000000000ffff0000ffff0000cccc0000cccc
  | 1, 13 => 0xffffffffffffff00ff00ff00ff00ff00ffffffffffccffccccccccccccccccccaaaaaaaaaaaaaaaaffaaffaaffaaffaafcfcfcfc00000000fcfcfcfc00000000aaaaaaaafafafafaaaaaaaaafafafafaffffffffffffffffffffffffaaaaaaaaffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000
  | 1, 14 => 0xfcfcfcfcfcfcfcfc0000000000000000ff00ff00ff00ff00ff00ff00ffffffffcc00cc00cc00cc00ccccccccccccccccffffffccffffffccccccccccccccccccfffffffffaaafaaafffffffffaaafaaaff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ccccccccffffffffcccccccccccccccc
  | 1, 15 => 0xccccccccccccffffccccccccccccffff000000000000000033333333fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffaaaaaaaaffff0000aaaa0000fafafa00fafafa00fafafa00fafafa00ffffffff05050505ffffffff05050505fefefefefefefefeccccccccccccccccaaaaaaaaaaaaffffaaaaaaaaaaaaffff
  | 2, 0 => 0xf0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f500000000000000000f0f0f0f0f0f0f0fcccc0000cccc0000ccccccccccccccccffffffffffff0000ffffff00ffff0000ffffffffffffff000000000000000000ffffffffaaaaaaaaffffaaaaaaaaaaaa00000000050505050000000005050505ffffffffcccccccc0000000000000000
  | 2, 1 => 0xff00ff0000000000ff00fff0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0fffffffffafafafaffffffffaaaaaaaaffffffffffff0000cccccccccccc0000aaaaaaaaaaaaaaaaaaaaaaaaffffffff33333333333333333333333300000000ffffffffffffffff3333333300000000
  | 2, 2 => 0xff00ff00ff0fff0fff00ff00ff0fff0fff03ff03ff03ff03ff03ff03ff03ff030000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000ffff0000ffff0000cccc000000000000fffffffffcfcfcfccccccccccccccccc00000000333333333333333333333333aaaaaaaaaaaaaaaaafafafafafafafaf
  | 2, 3 => 0xccccccccffccffccccccccccffccffccff00ff00ff00ff00ff00ff00aa00aa00fffffffffffffffffafafafafafafafaffffffffccccccccffffffffcccccccc3333333322222222333333332222222233333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00
  | 2, 4 => 0xffccffccffccffccffccffccffccffccfffcfffcfffcfffcfffcfffcfffcfffc00ff00ff0000000000ff00ff00000000ffffccccffffccccffffccccffffccccffff0000ffff0000fcfc0000fcfc0000ffffffffffffffffffccffccffccffccffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000
  | 2, 5 => 0xffff0000ffff0000ffffffffffffffff00000000333333330000000033333333fffafffafffafffafffafffafffafffa0f0f0f0f000000000f0f0f0f00000000fffff0f0fffff0f0fffff0f0fffff0f0ffffffccffffffccffffffccffffffccccccccccccccccccffffffffffffffff00000000000000000000ffff0000ffff
  | 2, 6 => 0xffffffffffffffffffffffffff00ff00000000000000ffff000000000000ffffffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff000ff00ff00ff00ff0000000000000000ffffffffffffffffffffccccffffcccc00000f0f00000f0f00000f0f00000f0fffffffffeeeeeeeeffffffffeeeeeeee
  | 2, 7 => 0xfffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f0000000000000000000000ff000000ff000000ff000000fffffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfccccccccc03030303030303030303030303030303fffffffffffffffffffffffff0f0f0f0
  | 2, 8 => 0xffffff00ffffff00ffff0000ffff0000fffffffff000f000fffffffff000f000fefefefefefefefefefefefefefefefefffff0f000000000fffff0f000000000ffffffffffffaaaaffffffffffffaaaaffccffcc00000000ffccffcc00000000ffffffffff00ff00ffffffff0000000000330033003300330033003300330033
  | 2, 9 => 0xfffffffffffffffffff0fff0fff0fff0fffffafafffffafafffffafafffffafafffffffffffffffff0f0f0f000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffff0000ffffffffffff0000fffffffffffffff0fffffff0fffffff0fffffff0ffffffffffffff00ffffffffffffff00
  | 2, 10 => 0xfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0fffff0f0fffff0f00000000000000000ffccffccccccccccffccffccccccccccfffffffffffffffff000f000f000f000fffffffffcfcfcfcfffffffffcfcfcfc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x502410020584d81409040680418605020060c06819814090400c3213605024100308061812080b80c020660504810030b0198121501808020660502410030a04d8141204008160660482022030800581408018301e06605038060d008198140904030160660502410030381980a040180802006
  | 6, 0, 1 => 0x4820500200819814091380c4c0160482006020f04d814090400c4a06605024422411819814090408842066050243e030104d82408018083c0660504810030104d814090400c400660502410030b04d814120f80c0406604820060c0f01981408018081e13605074060d00819812080e06c02066
  | 6, 0, 2 => 0x48dc06360081981409040900413605024103500819868090400c04006050200633008198141204090040661902812080180985e09040b8041360502410030104d81409040c4041360502410031801985e12040b804066040b4060d00819814090400c581861582410030100581409040a804296
  | 6, 0, 3 => 0x20028240801809814092200c200160502406021c84d814090400c86136049080641008198800a04820060c605024103f01061812081f00c360160502410031e84d8143c0400c200160504806021c81981409040a804136050240602008ed814090400c7406605024060c1c81981208170e002066
  | 6, 0, 4 => 0x29024882a010058800a2882006026050249c030104d814090400ca013605024104f01129814122700c040660502410032684d81208169300206605024104b01129812040186c0206604820060200925814092400c02066050208e0d00819812081f86c0206604918061b00819814090400802456
  | 7, 0, 0 => 0x28100301004b80670002812081180416067000281208120080c297000281208018080c5b7001541208018583c067000281021018581e06700028125a0400c8606700028120801858025970016012082b80c040670002812032b004720670015410030103c3c06700028124401808020670002812082a004864a7001480a0801808020070010014090400c04537000240650008e43c067
  | 7, 0, 1 => 0x240667008e43c067000284e03010041e66700028ca080185802067000bc1208170500206700028c8090400c040670016014090400c7a0670002812080d80416067001001409040fc040170010014090418c020b7001881237019400206700028100306804c20670002812083000c040670002812080197c02067000bc14090400c04137000281208019780206700028125d1200486067
  | 7, 0, 2 => 0x1001409040a804017001b814090400c04067000280401058e41e0670002810030d8041e0670010014080198c020f70002812083680c040670002812270185802667000281c03010041e067000281208019b002067000281208019ac020670015414090400cce0670002812080102cd40670002810012182c1e06700028d208018580206700028120801804d00670015414092700c04067
  | 7, 0, 3 => 0x1541409041dc060670002812160082c7206700154143c0400c040670002812082a008027670014812081f808020070002810030103cd406700028ea091089004067000241003009843c067001d01003010043c0670002810030690402067000281208019cce406700028120e01858020670016014090400c86067000281208019c42c067001c0800a0482006637001001409041bc04017
  | 7, 0, 4 => 0x14812081080c04007000280616008e41e06700148120815008020070002812083c00c2c0670015414090400c2006700024107c018083c0670002410033d9400206700100120801940021e700028120801004f4067000281079010041e06700024840801858020670010014090200c0401700028120801858d4067000281078018081e06700028120801940a60670016014090180872067
  | 7, 0, 5 => 0x218a4090400c04017000bc102e010041e0670021414090400c040670002812081f940020670002812080180802847000281021018581a0670002410210102c3c0670002812830400c0406700188123701a0802067000281208018080c8170002812083c85802067000241003010780c18700029000801808027f70002812083f00c040670010014093e80c040170010014090400cac017
  | 7, 0, 6 => 0x1c014090400d16067000281208018051406700028120801898020670002812083794002067000281208151400206700148120801958020070010014092e8900401700224120801808020670002042030103c3c067002210e080180802067000bc1208170580206700028120810890860670010012080199c021e70010014092d0200602700154140904068040670014812040180802007
  | 7, 0, 7 => 0x100140904058020b7000244e03010043c667000281208018581806700244140904240040170014812080180486007001a41003010043c067001c0800a04820040b70002812082386c0206700028120847804160670023814090400c040670015414092200c04067000281208018051a06700100140801004160f7000241021018583c0670010014090400d180170002810030d83402067
  | 7, 0, 8 => 0x2812080190c0c2970015414090400ce4067000241003118043c06700148120301004720070015414090190c720670002812081080cce0670015414090400cbe067000281208238080206700028120801a54d406700100b00a04820060270002410012182c3c0670016014090400c9a067000281094018340206700028120801a4c02067000281003490041e0670002812040194002067
  | 7, 0, 9 => 0x25c800a048200602700028e82701808020670002006012183c3c067000281203010e40c297001c0800a04820061670002812082a140024a700100140801858020f70002806160680472067000240401058e43c067000281208018e002067000281208018092c0670002410030d8043c0670010012080198c021e700028121d0185802067001c0800a0400c040f7000241c03010043c067
  | 7, 0, 10 => 0x2812080102d3c0670002812081080c20067002213a080180802067000241079010043c067000281208018093806700028125d12140020670002810034d8041e0670000c04011c83c3c067000241078018083c06700028ea093b80c020670026812080186c0206700028125a0400ca0067000281203010053266700028109801834020670002878081080c040670002878081500802067
  | 7, 0, 11 => 0x2812080192c0406700028120801a8486067000287808018048606700188123701858020670002812033380472067000281208018080c1370016014090400ca00670002410370186c02067001886e03010041e067000200602500043c0670010014090408448027000280a0801004160670002810500082c1e067000281208018093e067000240616008e43c0670015414090400c18067
  | 7, 0, 12 => 0x100aa0a0480c04397000281208018094c0670015414090193472067001001408018581a017000294a08018580206700100120801004161e70002812441080c04067000281003010054806700028124415008020670016014092700c04067000281208010054606700028780301004720670002812085100c040670002812081f00c2c017000280a08018580206700100aa0a0482006437
  | 7, 0, 13 => 0x28120801858a60670002812081080ce40670015414090f80c04067001001003010041e1e70002812210190c72067000281208300a8040670002812081080cbe0670002812081517c0206700028120308004720670002950090400c04067000241003490043c06700028120341004720670002810030114c1e0670010014090400c0429700028120801a9c2c06700028120801804c2067
  | 7, 0, 14 => 0x28120801ac002067000281203010055e067002b8800a04820060270002812085680c040670015414090400d2a06700028103f010041e06700100120801858021e700028120810890a0067000bc14090700802067000281203560047206700028120801809560670002810030100554067001c080090400c041e7000281203318047206700028120801aa402067000241003478043c067
  | 7, 0, 15 => 0x281203010056a0670002968090400c0406700028102a010041e0670015414090400c04137000281208018d80206700148120801940020070010014090400cce0170002812030a004720670002812082780c040670002410034d8043c06700028124401804860670002812081f8580206700028120801acc0206700028124601858020670502422031200802068002c814095880c04067
  | 7, 1, 0 => 0x2812085c80c040670016014090400c28067001001409041dc06017000280803010041e06700100aa0a04820064d70010014090400c04a1700100143c0400c04017000281208019400c29700028120837858020670002812082b004160670002812081505802067001541409019407206700028120801809700670002410500082c3c067000281208150096e067000281208018056c067
  | 7, 1, 1 => 0x2812bc0400c04067000281054010041e4a70002812080186c020670010014bb0400c0401700100140904084064370002410670082c3c0670010014090400c2001700028120401858020670010014090400d040170000014090400c180660015414090400c58067000141003010043c0670002006500083c3c067000281203009c8720670002812032f804720670002812080185974067
  | 7, 1, 2 => 0x15414090400cc20670015414740400c04067000281208013001606700028ba24010041e0670002410030114c3c06700024840801808020670002006670083c3c0670002410bf010043c06700028120801adc86067001c014090400c8606700028b408018081e0670002812082a058024a700028120801af8020670010014091080c04397001487808018080200700028d20801af402067
  | 7, 1, 3 => 0x28120801b0c02067001601408018081e06700024100301005840070002810160082c1e06700100aa0a048200650700029820801804e406700024103f010043c06700028120801941420670010014092200c04017000287808019400206700028125d120580206700160140904008160670010014090400c28017000281203012dc72067001c01409018087206700028125a0400c2c067
  | 7, 1, 4 => 0x28122101940720670014812440180802007000d014090400c0406700024106f010043c06700024102a010043c0670002812081080c041370016014090400c2c06700028120801809900670010014090400c02727000281208018058e067000294a0801804c206700100140901804863970010014090400cbe017000281208010058c067000281208010058a0670002812080180988067
  | 7, 1, 5 => 0x15414091380c046670002812086600c040670002410031706c02067000241003010799606700028060206804720670015414690400c040670002410032b0043c0670016014120400c040670014812080197c020070000014090400c04136000240803010043c0670002812086500c0206700024102d018580206700028121f018048606700028120801808180670002812080185992067
  | 7, 1, 6 => 0x281016068041606700024b408018083c0670016014090f80c04067000281208108902c0670015414090700c0406700029a00801858020670002812270180802cf70010014090400c2c0170014812080100416007000241003670043c0670015414090410c16067000241054010043c4a7000281021120081e067000281208668080206700028124401940020670010014090400c04b77
  | 7, 1, 7 => 0xbc12083d8080206700148120801858020070002812086a008020670002004010583c3c067001481208018096e0070002812081080cc2067001481003010041e0070015414080190c1e06700028120801805a606700028120801b480206700024ba24010043c0670002812080102c0c2970015414090102c720670002812d101004160670015414090400c3606700100aa0a0482006637
  | 7, 1, 8 => 0x1011c0a048200602700028120801a9c36067000281208018093c067001601208018083c067000281208018580c2970016014090400c0413700028784401808020670015414090185872067001c0800a04820068b70002410160082c3c0670010014090408406507001541409041e4040670002812030127c720670002810030103c0c297001541403010e41e0670002812086a80802067
  | 7, 1, 9 => 0x29b208018080206700028120801809b00670002878080197c020670002812083380416067001001408018081a01700024102e01005ae067000294a08018080206700028122737808020670002006160083c3c067000bcaa09040b804067000281208019416e067001c014090400ca00670010014090f80c040170018812110180802067001001409043580602700028120801808304a7
  | 7, 1, 10 => 0x28120801b74020670002812084a13002067000281208410041606700028120801805b80670002812083e00c8606700100aa0a04820040b7001541409041341606700028120801805b606700028120300984720670002878080100416067000281003338041e0670010014090400db401700028e8080180486067051d4123e01808020680022014080188c0206700028120801a9c04067
  | 7, 1, 11 => 0x2810030b005c00670002812270180802df7000281077018041e0670002812083788c020670002812083180416067000287808018096e06700100aa0a0400c040f7001541408019341e06700028120801b780c1870002812081090c16067000281003012841e067001001409019400239700028120808004160670015414090400d24067000241021120083c0670002812080190c0c187
  | 7, 1, 12 => 0x28120801b24c20670002812087180c040670002812270400c20017000281003080041e0670002812031208c0206700028121f019400206700100aa0a04820061670002812080e05802067000281208018594206700028120301005c40670002812081080c3606700100140904084066370002812081100c0206700028780801858020670002812087080c02067000281203010e40c187
  | 7, 1, 13 => 0x281208018097406700028d20801804860670002812087305802067000241003010780c2970015414090400d36067001541203010e43c067000284203010e41e0670002812080a00416067000200616068043c06700028120801b9402067000281208018080ce47001c014090400cc606700028120815008020670002812440197c020670015412080190c3c0670002810210190c1e067
  | 7, 1, 14 => 0x2812012182c72067000288803010041e0670002812082f80416067000241003013ac3c067000281208018099606700188aa091b80c040670010014090400c026170010014740400c04017003a814090400c0418700024100301005d2e8700154140904140160670002812210185872067000281227018048666700029ce090400c04067000281244010041606700028ea093c80802067
  | 7, 1, 15 => 0x280601218e41e06700100140976820060270010014090400c041870002810032f8041e0670002812083c00c86067000281208019340c187000bc12087600802067001001409041f00602700028124401858020670002812030d804720670010014090198c023970002812080190cd4067000281244018096e067001541408019401e0670002812031180472067000281208009c816067
  | 7, 2, 0 => 0x3cc14090400c04067000281208012dc16067000241003012843c067001c014090400816067000f01003010043c0670002812271089004067003c814097880c04017000241003780043c0670002812ef018080206700028120801bb8020670002812083c804860670002812080197d6e06700100140904084040b7000281203010e4d4067000281003009c81e067000241003338043c067
  | 7, 2, 1 => 0x2812f601808020670010014090400dea01700028121f0185002067001001409040840616700028e8080194002067000241003410043c067001601409040c4040670002410110194002067000200667500043c067000bc12081700486067000241077018043c067000281208018098006700100aa090400c041e7001541208019343c0670010014081080c040f700028120801bd002067
  | 7, 2, 2 => 0x100140904004860b7000281208018596e06700028120801809f006700024102d0180802067001c014090400c2c0670002812080185802f770002812080180992067000241003318043c0670002812082a00c042970010014690400c04017000281003012dc1e06700028120812008a60670002410210190c3c067001c01408018081e067000241003080043c067001541409040fc04067
  | 7, 2, 3 => 0x2812087d80c040670002812081094016067001605e09040b804067003e814090400c040670002812081080df20670010014090100416397000280a081f808020670010014090400c36017000281208019400c187001541409041bc04067001541409040a8040670010014090700c040170010014090400c460170002812083e00ca00670025c14090400c04067000244203010e43c067
  | 7, 2, 4 => 0x28120801805fc067001541208019403c0670014814090400c04187000281021019401e06700100140301004720f7001001409041e006027000248803010043c0670015414090200c0406700028120801808002970002812087e80802067001c0800a04820064370010014090400c046a700028120801934d40670002812fc0400c0406700100140801804860f70002410030a0043c067
  | 7, 2, 5 => 0x2812080180803037000240601218e43c067000283e03010041e0670002410032f8043c06700154140904150044a70002a04090400c040670002812080180a020670002812080185803007001001409018580239700028120801bfc020670002812cd0100472067001001409041e4040170002812084980416067001c0800a0480c0439700028100206804160670002812034780472067
  | 7, 2, 6 => 0x18812370180486067000281208010060c4a70002812d101808020670015414092e89004067000241003360043c0670015412080199c3c0670015414090400dbc0670002900090400c2001700028121f0185802067001005e09040b80401700028122701940026670010014090400e0a017000280a0401808020670002a0808018080206700028d2080194002067000241003009c83c067
  | 7, 2, 7 => 0x241003012dc3c067001c01208018083c06700024110e010061a0670043014090400c0406700028120801c2c020670014812080186c0206700028120801940d40670002812080180a14067000bc1409041dc020670015414080102c1e0670002812500082c72067000281208018061206700028120801806100670002812088380c040670010012081080c041e70002812082385802067
  | 7, 2, 8 => 0x2812080199c02067000281208018062206700028120801840020070002812080190ca6067001541408018581e067000281208108a8040670002812080180a200670010014090400d1e017000246e03010061e067002b814090400c040670002812083c940020670010014090400d24017000280a030100472067000280650008e41e0670002812083c00ca00670015414090405816067
  | 7, 2, 9 => 0x2812081f80486067000241021019403c0670010014090400d3601700028120801bc00206700028100301005c006700100120301004721e70002812080098416067000281003010062a0670002812030114c7206700028120301006280670016014090409004067000bc1208171400206700100120801804861e70002810030844c0206700028120801c48020670002812081f95802067
  | 7, 2, 10 => 0x2410210199c3c0670002812040195802067000bc14120400c0406700028e808018580206700028131701808020670002812083780486067000281208150048606700100c4091b80c04017000200602068043c0670002812080102c0c1870002813160180802067000243e03010043c06700100140904140020b7000281003009841e06700028100333a80020670002878080180802067
  | 7, 2, 11 => 0x2812083e00c2c0670015414098f00c0406700028120401804860670002810030103c0c1870002812088e80c042970047012080186c020670015414090400e36067001c0800a048200650700154a4090400c04007000281208018063406700028122a0100472067000263203010063006700028107c018081e06700028120801ab0020670010014050400c0401700100140801940020f7
  | 7, 2, 12 => 0x28120801be40c2970002812081085816067000281208018580c187000281123018580206700028132201904020670048640090400c040170002410038f8043c067001541408018581a0670015412080102c3c0670002810210102c1e067
  | 8, 0, 0 => 0x2002812080194002068050264c080180802068048200602008e43c0680502410770180802068050241003010064a068050241011018080206800028120801804e40670002812030090c720670002812080197c020678e02812081080c04068310241003010043c0680015414090400ca00670502410033380802068000281244018080206705024100301005d20682a82a48090400c04068
  | 8, 0, 1 => 0x50244e081080c04068051d41227018080206820028120801808020b8050241003010040c59805024100301005ae0681795414090400c0406804820062e010043c0682014814090400c04018000281208018096e067001c014090400c04067054a8120801808020689482812080180802068050241003010065006804c9c1003010043c0680502410030b004c20680010014090408406027
  | 8, 0, 2 => 0x488281208018080206800100140901808023970502410032f8080206805024100301006580680549012081080c04068050244e03010040c6680010014090400c0243717828120812008020680502410030b0040c4a82a8281208018083c068958241003010043c068050244e0312008020688e028120301004720680502006020083c0c4a8050241003010040c7f80502410030b10402068
  | 8, 0, 3 => 0x502410030b06c02068050244e03010047206805024100328004160682a82812081b80c0406829028120801940020682a8281208018c404068051d0120801808020682002a40090400c040182a8281208018080c18800028121f0180802067050244e0801804860684402812080100416068051d412080188c0206831028122701808020682002812080198c020680002812081080ca0067
  | 8, 0, 4 => 0x28120328004720671782812081080c040689815414090400c040680549012030100472068051d6560801808020682a82812082a00c04068050241094018580206800154140904008160672047014090400c040180502410980100416068908281208018080206844028120801858020682a82900090400c040689790014090400c04018050241003010065c068050265a081080c04068
  | 8, 0, 5 => 0x2a8281208018080c0082a828120801808d4068051a412080180802068050241021018083c0682002812080100416068054c8120801858020680015414090400c2c06705024100301006620680502410980185802068050241003010060c068048200602008780c4a820028120801a40040181782812081700802068001541408018081e0672a828125d0400c04068050213003010041e068
  | 8, 0, 6 => 0x2002a48090400c04018051d412370180802068178281203010047206805024102a018080206800028120801804c206700028e80801808020679a828120801808020682002812080185802068178281208018048606805024100301005840689a028120801808020683810014090400c0406844029000801808020682002812270400c04018050241003010040d338200281003010041e068
  | 8, 0, 7 => 0x502410212a00c040689b828120801808020682c0bc14090400c0406800028120810808160672a828ea090400c04068000281208018080c187050264e084c00c0206805026440801858020680520012081080c04068050240602008e43c0680002812083e00c040670010014090400ca0017440241003010043c06879028120801808020680502410030090c3c068050241003010066c068
  | 8, 0, 8 => 0x290281003010041e06800028d2080180802067050241003010040ccf80002812081080c2c06705024103701804860682a8281208018080c668001541208018083c067000281021018081e0672902812080100416068048213003010043c068310281237018080206805024103e01808020682a82812080185804068050244e0801940020682a828120801890040689c02812080180802068
  | 8, 0, 9 => 0x502410030b004160680520012030100472068050241003010067206800028120e0180802067200241003010043c06805024100301004c2068050240602008e64a06829028120801858020680002812080090c16067200bc14090400c04018050241021018080c00805024102a010040c0080502006020082c1e068000281227018080266705200120801804860683115414090400c04068
  | 8, 0, 10 => 0x54f01208018080206805024a803010047206800028120801808d40670002810030090c1e06705024ba0801804860680502410033d8080206820028120801808021e89d8281208018080206843028120801808020680002812020082c720672a8281208018087206844028ea0801808020680002812080186c0206705024113a01808020680010014090400cc60170502410540180486068
  | 8, 0, 11 => 0xbc12081700802067050240602008e40c0080502410030100680068051d412083780802068051d412081080c04068054fc120801808020682a8281208018b8040680502410030090c0c0080502410020082c0d3e80002812030b004720670002812083c80802067050241003010067a068048200602008780ce882a82813270400c04068000280602008e41e0670002812083c00c04067
  | 8, 0, 12 => 0x8e02812080185802068050241003010040cdf800100140904008020b7050241054010040c4a8050241003280043c0682002900090400c040188e0281003010041e0681782812084c00802068000241021018083c0672a82a56090400c040680502410210185804068051d4120312008020682002812081b80c0401817828120801940020688e02812080100416068a082812080180802068
  | 8, 0, 13 => 0x502410940180802068051d412030100472068050244e080100416068001c0800a0482006027050241003338043c068050268408018080206800100140801808020f720028125d0400c040189490014090400c04018051d41208018048606800028120801a48020670482006020082c3c0680502410030106c020682002812082a00c040183102812081080c04068290241003010043c068
  | 8, 0, 14 => 0x54901208010041606800028120801a6c02067000240602008e43c067050264e081080c04068051d4132701808020680509c1003010041e068200281208018080200805024061601004720680502410030090c0c6680502410370194002068a195414090400c040680002410030090c3c06705025300e018080206804c641003010043c0680010014090400c2c0170502410031200486068
  | 8, 0, 15 => 0x502410030090c7206805510120801808020682a8281208018080c4a817828120801850020680018812370180802067050241054019400206831028120301004720684890014090400c0401800028120828004160672002812087880c04018050248808018080206805024111d1080c04068050244e0801858020680520012080194002068054c8120801808020683102812080180486068
  | 8, 1, 0 => 0x50241003280040c00844028120801a3c0206820028ea090400c0401805024100349008020688e0241003010043c068050240602008e40d3380551c12080180802068a302812080180802068050241003010061e06805024102101808a60680549012080185802068054ac12081080c04068000281003280041e06705024ba0801940020680502410ec01808020680502411451080c04068
  | 8, 1, 1 => 0x5915414090400c040682002812080180802668178281208010041606800100120801808021e705026440801808020682c15414090400c04068050241003010040ce88290241003010040c008200281208018580401820028120801890040182a82812085880c0406800028120801808a60679090014090400c04018a4028120801808020680502410031700486068050264e030100472068
  | 8, 1, 2 => 0x28120837808020670002812081500802067050f01003010040c008178281208018580206805524120801808020680489c1003010043c068054ac120301004720680502410020082c3c0682018814090400c04018178281003010041e0684415414090400c040680002812081f808020670502410034d808020680482006020087a1a0682902812080180802008054ac12080180486068
  | 8, 1, 3 => 0x502410212b80c040684d02812080185802068050241003280040c668000241003280043c0672002813270400c04018050241003010053206800028120401808020670502410031214002068920241003010043c0687515414090400c040680502410030b0043c0682a82812084c00c04068048221c03010043c068051d41208019400206820028120801808023980502006020083c3c068
  | 8, 1, 4 => 0x5024103701858020682002a56090400c0401800028125d1200802067000241003338043c06700028125a0400c04067a50241003010043c06817828121f0180802068050206e03010041e068310281208019400206805200120801004160682015414090400c0406805026320801808020687910014090400c04018050250e0801808020680002812082a008024a7200281208018b804018
  | 8, 1, 5 => 0x51741003010041e0680016014090400c04067178241003010043c0680002812080b004160670502410032f8040c0084402812081080c0406805020a803010041e068054801208018080206805200120801858020680002810020082c1e06705024100328004720680502410030090c0c4a82c02812081080c040680552c12080180802068050248803010040c0080502410540100416068
  | 8, 1, 6 => 0x50241003a680802068050241003010040c7680502006020083c0c0080502410020082e5806805274120801808020680502410981080c0406831028120801a0802068a6028120801808020680002810030b0041e06705024ba0801858020680482006020087a3006805024100317140020680502410020082c0c0089782812080180802068050241003010040d3e80502410540185802068
  | 8, 1, 7 => 0x20028120801808024a8048206e03010043c0682002812081080c04068050f012080180802068000281208108900406744028120301004720682a82812080180816068048200667010043c06804820060200ba43c0682a94814090400c0406844028120801804860680502410030b0040c008050269e0801808020680553812081080c04068054ac12080194002068050241003012dc0c008
  | 8, 1, 8 => 0x281208018080c29705024110e0180802068001541409018087206705025300301004720680002810030b034020670002410020082c3c067050244e083c808020680502410160100416068400241003010043c068a80281208018080206800148120801808020070015414090400c86067290280a080180802068050241003010040cf78050241021018080c298051d412080100416068
  | 8, 1, 9 => 0x50241003010040d00820028120301004720680502410030b0040c6680002410030b0043c067050241003120580206820028120801804860680502006020083c0c668310281208010041606805026a40801808020680002006020083c3c067049741003010043c068050241003a880802068050200616010041e068050200624010041e068051d41208018580206804820a803010043c068
  | 8, 1, 10 => 0x28780801808020670502410030b13002068050264e0801004160682902812081080c04068050200602008e41e068050241098010040c4a80002812080199c0206731028120801858020688e15414090400c040680552812080180802068048200602008780c008050241003280040c4a8050241003010040d5382022014090400c040182902812081f80802068310281003010041e068
  | 8, 1, 11 => 0x5020062e010041e0682902812080195802068050264e0801858020680002812081080c860670002812080184002067aa82812080180802068aa02812080180802068050200616010340206829028120401808020680549c1003010041e0680002812083b80c0206700100aa0a04820060270015414090400c9a0672002812084c00c040180502410030b004720680002812080180942067
  | 8, 1, 12 => 0x48200602008780c66829028120301004720684d028120801808020681782812082a008020680502410030090c16068048200616010043c0680555c12080180802068048200624010043c06829028120801804860680502410031705802068000281221018087206744028120801940020682a82812270400c040683a8241003010043c068054ac120801004160680555812080180802068
  | 8, 1, 13 => 0x54ac12080185802068
  | 9, 0, 0 => 0x50264e08018080206805024100301004720683102812080180802068050241003010040c668000241003010043c0670502410030b008020680502410031200802068051d412080180802068050241003010040c0080002812080185802067000281003010041e06705024ba0801808020680502410540180802068000281208010041606705200120801808020680502410370180802068
  | 9, 0, 1 => 0x549012080180802068050244e0801808020680010014090400c040178e0281208018080206800028120301004720670002812080180486067050241003010041606829028120801808020680002812081080c0406720028120801808020680015414090400c0406705024109801808020684402812080180802068050241003010040c4a8054ac120801808020680502410031700802068
  | 9, 0, 2 => 0x50241003010043c06817828120801808020680002812080194002067
  | 10, 0, 0 => 0x2812080180802067
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 58
  | 7 => 76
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
  | 0, 0 => 0xfff18c71c9fffffc0f033f33ccfdffffffffff000000000000000000fff0000000ffff00000000000000fc0ffc0000fc00fc000000000000000003ffc003f003ff00ff0fc3fce38f83f038000003f0fcf0ef3bc3000e738e36e38ce38ce2ccdcb7320000000000000000000000000000
  | 0, 1 => 0xfffffff0000ffffff000003ffe00f8000000000000000ffe003fffff00000000000000000f0ef3800000e738e36000003f0fcc0cc3302fffffc003ffc0ffc00ff00f03c030000000000ffffffffff00000000fff0000000ffff000000fffffc00fc0ffc0000fc00fc0000fff003ff
  | 0, 2 => 0x3f0fc00000000ffffffffff000003f0fcf0ef3bc303f003fffffc00fc0000000ffc00000003f000000003f0fcf00f03c0000e73fff60000000000000000000000000000ffff000000ffdff4000000000000fc00fc000000000000ffffffffff000003f0fc00000000
  | 0, 3 => 0xfc00fc0000ff0003fcffffffffff0000000000fffffffffc0ffc00000000000000ffe003ff000003ffc003f003ff00f00f03c00000000000000003f0fc00000000000003ffc003f003ff00cc0c8330e38ff3fffe000003f0fcf0ef3bc3000e738e36000000000000000000
  | 0, 4 => 0xfffffffffffc00fc0000fff003fffc0ffc0000000003f0fc00000000fff18c71c9000003f0fc332348cd00000000000000000000ff0003fce38f8000000000000000f0ef3bc30000000000000003f0fcff0003fc000e73fff6e3fce3ffe2ffdff7fe000e738e36000003f0fc00000000
  | 0, 5 => 0x3ffc0ffffffffffff0fc3fc000000000003f003ff0000000000000000000003f003fffc00000000ffffffffff000003f0fcc0cc3302ffffffffffffffffffff00000000000003ffc003f003ff00ff0fc3fc000e73fff6000000000000000000fffffc003f03f003ff0000f03c03
  | 0, 6 => 0xfc00fc000000000000fc0ffc0000000003f0fcf0e003c3000003ffc0000003f0fcff0003fc000e73fff6ffffffffff00000000fff00000000000000000f0ef3800fff18c0009ffffffffffffffffff0000038e0003f003ff00cc0c8330000e73fff6000003f0fcf0cf33c2
  | 0, 7 => 0x3ffc003f003ff0000000000fffffffffffc00fc000000000000000e03f030000003f0fcf0cf33c2fff0000000ffff000000fffffc00fc0ffc000003ff03ffff000ffc00000e73fff6000003f0fc0000000003f003ffff03ff03ffff000ffc00000003ffc0000003f0fcf00f03c0
  | 0, 8 => 0x3ffc003f003fffcff0fc3fcfc0ffc0000fc00fc0000f0e003c3000003ffc0fc0ffc00ff00f03c03fc0ffc0000fc00fc0000fff003ff1c707c0fc7fffffc0f030f10c43c0000000000fc00fff0fc00000000fc0ffc00000000000000f0e003c30000000000ffffffffffffffffff
  | 0, 9 => 0xe73fff603f003ff00ff0fc3fc000e700000fc00fc0000ffd003fe000e038030000003f0fcc0cc3302000003ffc0000003f000f00f03c0000e738e3603f003ff00cc0c8330000003ffc000000000000000000000000000000000000000ffffffffe38f8000000000000000ffef3bff
  | 0, 10 => 0xe3fce3ffe200000000e38f83f038000003f0fc00000000000e738e36ffffffffffccdcb732ffffffffff03f003ff00ff0fc3fcfff18c00091c031c001d00200801ffffffffffffffffffff000000000000000000ffff000000fffffc000000000000000003f0fc00000000
  | 0, 11 => 0xe38f83f038000003f0fcf0ef3bc3ffff83f038000003f0fcf0ef3bc3fc0fffffc0fff0ffff00ffffc3ff000fffffff000003ffff000003ff000e738e36000000000000000000000e738e36ff8cff8ce2ccdcb732ff8ffff038000000000000000000000e73fff6ffffffffffffdff7fe
  | 0, 12 => 0xffffffffff000003f0fcfffffffffc0ffc0000000000000000000000fff0000000ffff000000f0ef3800000e738e36ffffe3ffe2ccdcb7320000000000000003f0fcf0ef3bc3fc0ffc0000fffffffffffff003ff0000000000fffffc0f030f10c43c000e73fff6e3fce3ffe2ffdff7fe
  | 0, 13 => 0x3f0000000ff0fc3fcfff18c71c9ffffffffffffffffff000e73fff6e3fce3ffe200000000ffffffffff000003f0fcffffffffe38f83f038000003f0fcfffffffffff18c71c90000000000332348cdfff0000000fffffc0000fffffc001c70000000fffffc0f030f10c400
  | 0, 14 => 0xe38f83f038000003f0fcffef3bff000003ffc0000000000000000000fffffc0000fffffc0000fffffffffff0000000ffff000000fffffffc000e738e36ffffff8fe3ccdcb7320000000000fffffc0f0300000000000e73fff6e38ce3fce2fcdfb7f2000e738e36ffffffffffffffffff
  | 0, 15 => 0xfff00000000000000000000000000000000000e3fce3ffe2ffdff4000000000000fc00fc0000fff003ff000e738e36e3fce3ffe2ccdcb732000000000003f003ff0000000000fffffc003ffc0ffc00ff00000000000003ffc00000000000ff0003fc000e738e36e38ce38ce2ffdcb7fe
  | 1, 0 => 0xffff00000000000000fffffffffffffffffffffffffffffff18c0009fffffffffffffffffffff003ffc0000000000000000000000e738e36ff8cff8ce2ccdcb732e00f800000000003f0fcf0e003c3fff18c0009000000000000000000ffffffffffffff000000fffffc00
  | 1, 1 => 0xe380000000000003f0fcf0ef3800000e738e36ffffffffffccdcb7321c707c0fc7fffffc0f030010c400000003f000000003f0fcf0ef3bc3000e038030000003f0fcf0ef3bc31c707c0007fffffc0f030f10c43c0000000000fffffc000000000000fff0000000fffffffffffffffc00
  | 1, 2 => 0xe73fff6fffffffffffffffffffff18c71c91c031c001d332348cdffff8ff1f9000003f0fcf3ef7bcfffffffffff03f003fffcffeffbfffffffff03f000003f0fcf0ef3bc3ff8ffff038000003f0fcf0ef3bc3000003ffc0ffffffffffffffffff000000000003f003ff00ff0fc3fc
  | 1, 3 => 0xe738e36e3ffe3ffffccdcb732000e700036fc0ffc00ff00d034020000000000fffffc000000000000000e73fff6e38ce38ce2ccdcb732e38f83fff8000003f0fcf0ef3bc3fffffffffffffffffffff0ef3bc3000000000003ff03ffff000ffc00e38f83fff803f003fffcffeffbff
  | 1, 4 => 0xe738e36e38ce3fcfeccdcb732000e738e36e3ffe3ffffccdfff32fff0000000fffffc0f03fffffc3c000fffffff0000ffffff00000003fffffc003ffc0ffc00ff00f03c03000e73fff6e3fc000000ffdff400000e73fff6e38ce38ce2ccdcb732fff00000000000000000fffffc00
  | 1, 5 => 0x3f003ffff03ff03ffff000ffc00000e738e36ffffffffffffffffff000e738e36e3fce3ffe2ccdcb732e3ff83ffff000003f0fcf0ef3bc3fff18c71c91c731c731d332348cd000fffffff0000ffffff000003ffe3ff83ffff000003f0fcf0efffc3000e738e36ffffff8ce2ccdcb732
  | 1, 6 => 0xe738e36e38ce38ce2ccdcb7321c707c0000fffffc00000f10c43c038003fff803f003fffc000ff800000e700000fffffc0000ccdcb732000003ffc0000003f0fc00000000fc0fff8e36fffffffffffffcb7ff000e700000fc00fc0000ccd003320000000000000003f0fc00000000
  | 1, 7 => 0x3ffc00000000000ff0fc3fcfffffc00000000000000f0ef3bc3e3800000000000000000f0ef3800000e738e36ff8cfffcfeccdcb732fff0000000fffffc0000ffffffff000e73fff6000003f0e0f0cf33c2000e73fff6e000e00000ffd003fe000fff8e3fe38cff8cffccdcb733
  | 1, 8 => 0xfffffffffffffffc0f03fffffffffffffc0000fc0ffc000000f03c03fffffc003ffc00fc000000f00003000e738e36e38cffffffccdcb7ffe38f83ffff000003fffff0ef3bc300000000000000000000fffffffffff0000000fffffc0f03fffffc00000e738e36ff8fff8cffccdcb732
  | 1, 9 => 0xfc0ffc0000000000000000000000e38f83fff8000003f0fcffeffbff000003ffc003ff03ffffff0fc3fc000e738e36fc00fc0000ccd00332000e73fff60000000000ffdff7feffffffffff000003f0fcffef3bff000e738e36ffffff8fe3cfdcf73e000e73ffffe38ce3ffffccdcb732
  | 1, 10 => 0xfffffc003f000000000000f03c03000e738e36e3fce3ffe2ffdff7fe000003ffc003ff03ffffff0ffffc000003ffff03f003ffffff0fc3fc0070000fc7fffffc0f030f10c43cffff83fff8000003f0fcf0ef3bc3fffffc003ffc00fc0000fff003fffff0000000fc00000000ffff3800
  | 1, 11 => 0xfffffc0000000000000000000000e38ff3fe3e000003f0fcf0ef3bc30000000000000003f0fc000000001c007c0000fffffc0f030f10003c0000000000fffffc0f03000000000000000000000003f0fcf0ef3bc3fff0000000ffff000000fffffffffff18c00091c731c731d332348cd
  | 1, 12 => 0x38e00ffff03ff00ccdcb730000003ffc0000003f000ff0f03fcfffffff03f000003f0fcf0ff3fc3fff18c71c9000000000000000000000e738e36e3fce3fffeccdcb732000003ffc003ff03ffff000fc0000000000000000003f0fc00000000000fffffff000003f0fc000003c3
  | 1, 13 => 0xfffffc0000fc00fc0000fff003ffff8ffff038000003f0fcf0ef3bc3000e738e36ff8cff8ce2fffcb7ff000000000003f003fffc00000000000e73fff6e38ce38ce2ffdff7feffffffffffffffffffffccdcb732ffffffffff0000000000ffffffffffffffffff000000000000000000
  | 1, 14 => 0xe38f83fff8000000000000000000fc0ffc0000fc00fc0000ffffffffe00f800000000003f0fcf0ef3bc3fffffff038000003f0fcf0ef3bc3000e738e36ffffffffffffdcb7fefc0ffc0000ffffffffffffffffff0000000000fc00fc0000fff003ffffffffffff000003f0fcf0ef3bc3
  | 1, 15 => 0xe38fffffff000003f0fcf0ef3bff0000000000fffffc0f03ffffffff000003ffc003f003ff00ffffffff000e738e36ffff000000ccdcb400000e700000e3fce00000ffdff7fefff18c0009ffffffffff00200801e38ff3fffe000003f0fcf0ef3bc3000fffffffe38ce38ce2ccdcb7ff
  | 2, 0 => 0xfff18fffc903f003ff00ff2fcbfd0000000000fc0ffc00ff00f03c03e380000000000003f0fcf0ef3bc3fff0000000fffffc0000fffffc00fffffc0000000000000000000000000e738e36ffffe38ce2ccdcb732fff18c0009000000000000200801e38f83f038000000000000000000
  | 2, 1 => 0x3f003ffff0000000000000ffc00ffffffffff03f003ff00ffffffff000003ffc00000000000ff0fc3fc000e73fff6ffffffffffccdcb732fff0000000000003f0fcf0ef3800000e738e36e38ce38ce2ffffffff1c707c0fc7fffffc0f0300000000fffffffffffffffc0f0300000000
  | 2, 2 => 0xfffffc003ffc00fc0000fff03ffffc7ffc0007fc0ffc0003fff007ff000fffffff0000ffffff0000000003f003ffff03ff03ffff00000000fff0000000000000000000000000e38f83fff8000003f0fcf0ef3bc31c707c0fc7fffffc0f030f10c43c000e738e36ff8fff8cffccfcbf33
  | 2, 3 => 0xff8ffff038000003f0fcffff3bfffc0ffc0000fc00fc0000ccd00332ffffffffffe3fce3ffe2ffdff7fee38f83f038fffffffffff0ef3bc30000700e06fffffc0f030c1084300000000fc0fffffc0f030f00c03cfffffffffffc00fc0000fffffffffc0ffc00000000000000fff003ff
  | 2, 4 => 0xff8ffff038fc00fff0fcffff3bffff8ffffff8fff0fffffcfffffbff000000000003ff03ffff00000000ffff83f038ffff03f0fcffffffc3fff000000003f0000000ffeff800fffffffffffc00fff0fcffff3bff0000000000ffffffffffffffffff0000000000ffffffffff00000000
  | 2, 5 => 0xfff0000000ffffffffffffffffff1c707c0fc700000000000f10c43cfc0ffffff6fffcffffe2fffff7ff0000000000fc0ffc00ff00000000fff003ffc0ffff03ff00fffffffcfffffff038fffffff0fcffffffffe38f83f038ffffffffffffffffff00000000000000ffffff000003ff
  | 2, 6 => 0xfffffffffffffffffffffff003ff000fffffff0000000000000003ffff8ffff038ffffffffffffff3bfffc0fffffc0ffffffffffffffc3ff03f003ffff000000000000000000ffffffffffffff03f0fcffffffc3000ffc003f0000fc00ff00000003e38ff3fe3efffffffffffcffbff3
  | 2, 7 => 0xffff83fff8ffff03fffcfffffffffffffc003f000000000000000000000003ffff000003ffff00000000fff0000000ffff03ff00fffffc00ffff83f038ffffffffffffffffc3e38f83f03803f003fffcf0ef3bc31c707c0007fc0ffc000300100400ffffffffffffffffffffff0fc3fc
  | 2, 8 => 0xfffffc0000ffff000000fffffc000000000000ffffffffffff0003fce38ff3fffee3fce3fffeffffffff0000000000ffff03ff0000000000fffe738e36ffffffffffffffff320000000000fc00fff0fc00000000fc0ffc0000ffffffffff000000000070000fc703ff000f030000c400
  | 2, 9 => 0xfffffffffffff0ffff00ffffc3fffffe73fff6ffffe3ffe2fffffffeffffffffff03f003ff0000000000fffffffffffffffffffffffffc00ffffffffffffff03ff00fffffffcffffffffffffff000000ffffffffffffffffc0ffffffff00fffffffffffffc0000ffffffffffffffffff
  | 2, 10 => 0xfff003ffc0ffff000000fffffc00fffffffffffffffc0000ffffffff000003ffc0ffffffffff00000000fff003ffc0fffffffffffffffffcfff003ffc0000000000000000000e38f83f038fc00fff0fcf0ef3bc3ffffffffff0000000000ff0003fce38f83fff8ffffffffffffeffbff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x49208430c049204805002702409cffffffffff924a924a93aa9ae6a8fff4212492ffff012048fffffc00fc0ffc9240fd20fc9524fff003ff492297ffc04bf04bff00ff0fc3fce38f83f038249527f0fcf0ef3bc3249e738e36e38ce38ce2ccdcb73292494a492d924a924a9300000000
  | 0, 1 => 0xbdedb6d0000fedfb7000003ffe80f9492406d206c9524ffe003fffff4212492b6df012048fafffc00b6df7bcf3fb6dfb7faffd8fdbf63b6dd68003fb40fb400ff00f03c0392494a492dffffffffff55651957fff4212492ffff012048fffffc00fc0ffc9240fd20fc9524fff003ff
  | 0, 2 => 0x92494a492dffffffffff55651957ffffffffffb6dfb7fafffaffffeb91b9492492fd20fc9524556ae557c30b83f028249527f0fcf06f1bc3ffffffffff924a924a93aa9ae6a8fff4212492ffff012048fffffc0092494a492dff6afedfb755600157ffffffffffb6dfb7fafffaffffeb
  | 0, 3 => 0xd80bdc9240fd20fc9524ff6003ff6db6b5b6d20000000000aa9ae6a8fc0ffc9240fd20fc9524fff003ff492297ffc04bf04bff00ff0fc3fc92494a492db6dfb7faff50651943492297ffc04bf04bff00ff0fc3fcffffffffffb6dfb7fafffaffffebb6df7bcf3f924a924a938898a620
  | 0, 4 => 0xffffffffffff6afedfb7fffae7fffe0ffed268b495b7f0fcfaf51bebcb298670e8249527f0fc726759cb48029492404920489500ff0003fce38f81b010249525b06cf0ef3bc3ca0b96d2686db56ff5fcff651bff6dbef7fff6ebfcebffe2ffdff7feb6df7bcf3fb6dfb7faffd8fdbf63
  | 0, 5 => 0xdb6bdfffedffffffffffff6fdbff00000249004bf04bff005505015492494a492dffffffffff55651957ffffffffffb6dfb7fafffaffffeb6db6b5b6d26db56db56cffffffffdb6bdfffeddbfadbff93ff0fc3fc6dbef7fff68248824a82aa9ae6a824942249124bf04bff0055952554
  | 0, 6 => 0x9009480000fd20fc952455600157fe4ffedb6db6dfb7fafffaf51bebcb2b97ffe86ff56ffffcff6fdbfffffffffffffffffffffffffffffffffd692492b6dfb5b06cfafffd4300000000006db56db56c55651957000213cf004bf04bff00dd0d8374ffffffffffb6dfb7fafffaffffeb
  | 0, 7 => 0x492297ffc04bf04bff00ff0fc3fcffffffffffff6afedfb7fffae7ffe38f83f038249527f0fcf0ef3bc3fffd6b6dbfffff936adbfffffc00fc0ffc92409095912048aa951aa8efbff7fffea6dda7fafefaffffeb03f0036dbf02df036adb000ffc00db6bdfffedb6dfb7fafffa6fdbeb
  | 0, 8 => 0xdb6bdfffedffffffffffff6fdbfffc0ffc9240fd20fc9524fff003ff492297ffc02645264a6caa6adaabfe4ffedb6dff6afedfb7fff003ff1c707c0fc7db6ad80f030f10c43c92494a492dffffffffff55651957fc0ffc9240b400b49024faf003eb00000000006db56db56c55651957
  | 0, 9 => 0xffffffffffdbfadbff93ff9fe7fcfc0ffc9240fd20fc9524fff003ffa28f03c038249527f0fcd0ed3b43492297ffc002d003fa00fa0fc3e8b6df7bcf3fdbfadbff93dd9da774492297ffc00240024a00aa0ac2a892494a492d924a924a9300000000eb8f95b2506db56db56cffef3bff
  | 0, 10 => 0x8424924ebfcebffe255451156e38f83f038249527f0fcf0ef3bc3b6df7bcf3fffffffffffddfdbf77ffffffffffdbfadbff93ff9fe7fc9241080009140314001d00200801ffffffffffffffffffffffffffff6db4212492effd012048fffffc008209024028249527f0fc50651943
  | 0, 11 => 0xf3cfcbf93db6dfb7fafff0ef3bc3ffffebfdbfb6dfb7fafffaffffc3fd2fffffc0fff0ffff24ffffc3ff000296db6d0000024a93000002a8249e73cf368248824a828898a620b49f7b8e36ffacff9de6ddfcb777ff8ffff2789000924090aa9a22a8ffffffffffffffffffffffffffff
  | 0, 12 => 0xefbfb7f6fa249527f0fcfaffffebfc0ffc92409000900000aa9002a8fff4212492ffff012048fffffc00b6de73cf36ffffebffeaddfdbf760000000000249525b06c50651943fe4ffedb6dfffffffffffff51bff0000000000492048050005000014fffffffffffbfefbfff3ffdff7fe
  | 0, 13 => 0x492295b6c04bf049b500ff0fc3fc49208430c06db56db56c776759df6dbef7fff6ebfcebffe2ffdff7feffffffffffb6dfb7fafffaffffebe38f83f038249527f0fcf0ef3bc349208430c0000000000022024088fffd692492fffffdb56cfffffd571c70680d87db6ad80f030f10c414
  | 0, 14 => 0xeb8f97f2786db56ff5fcffef3bffdb6bdfffed924a924a93aa0ac2a8fffffdb6d2fffffdb56cfffffffffff6b5b6d2ffff49b548fffffffc34de7b8f37fbeefb8fe3cddcb7361040480905db6ad80f03050000146dbef7fff6e3dce3fee2fedff7fa249e738e36efbdefbdeeddfdbf77
  | 0, 15 => 0xfffd6b6dbf924a924a93aa9ae4006dbc636db6ebfcebffe2ffdff55648029492406d206c9524ff6003ff249e73cf36ebfcebffe2ddddb77692494a492ddbfadbff9355050154b6dd68003fb40fb400ff00f03c03492297ffc04b604adf00ff0ac3fc6c9ef79e76ebaceb9de2ffdcb7fe
  | 1, 0 => 0x92494a492dffff936adb556518006db6b5b6d26db56db56cffffffff92410800097db77db57d55651957ffffffffff924a924a93aa9ae6a8b6df7bcf3fffeeffdff7ddfcb777e20f82d028249527f0fcf0e51bc39241080009100210001100000000ffffffffffffff936adbfffffea8
  | 1, 1 => 0xe38d036038249527f0fcf0ef3943249e738e36efbdefbdeeddfdbf771470680d87924a900a030010c400410283f000249527f06cf06f1bc3208e038030249527b0ecd0ed3b431450680007d92ad805030510041492494a492dffffffffff55651957fffd6b6dbffffffffffffffffd57
  | 1, 2 => 0x6dbef7fff6effdefffeeffffffffdb618c30c9140314001d22224889ebaf87f0f8249527f0fcf2ef7bcbfffffffffffffffffffffffffffff7dfebf03fb49fb7f0fff0ff3fc3ff8ffff278b495b7f0fcfaff3beb492297ffc06ff56fff6cff6fdbff000000000049b049b50055050154
  | 1, 3 => 0x26de73cf3fe3dfe3eefbccddbf32b6dd68003fb40fb400ff00f03c039249480000fffffdb56c55651957fffffffffff3cef3cef3eedef7baebaf97fff826d527fafcfaeffbebffffffffffffffffffffffffffff0000000000009501204800051800ebaf97fff86ff56ffffcffeffbff
  | 1, 4 => 0xb6df7bcf3ff7dff7feffdcfdbf73249e738e36e39de3aceaccddbf32fff4212492ffff492548fffffc1400094a492d0000b64ab7000000032494200012240524006c00f03c036dbef7fff6ebfc836ac2ffdff6a86dbef7fff6e3cce3cee2eedef7baefb42124922495012048fafffc00
  | 1, 5 => 0x1b00124920095012048000ffc00b6df7bcf3fffffffffffddfdbf77b6df7bcf3ffbfefbfff3ddddb776e3ff83fdbf26df27fafff0efffc349208430c00c310c310c332348cd000294924000006c9524000003ffe3bf83f4ba249527f0fcf0efffc3b6df7b8e36ffffffbdeeddfdbf77
  | 1, 6 => 0xb6df7bcf3ff3cef3cef3ccdcb7321c707c06c2db6ad805000f10c43c03a0036db802d5036ad8000ff800b6df798612fffffdb56cddfdbf77cb2b97ffe826d527fafcfa6fdbebfedfffdf7ffffffffffffffdbfffb40f788200fd20fc9524ddf00377820902492826d527fafc50651943
  | 1, 7 => 0x492295b6c04920489500ff0ac3fcfffffdb6d2b6dfb5b06cfaffffebe38d012010249525b06cf0ef3943b69f7bce3effbdfffdfeddfdbf77fff4212492ffff6db56cfffffd576dbef7fff6a2dca3fae2fadff7ea6dbef7fff6eb68eadfa2ffdae7fe249f7b8e3fe38cf78cf7ccdcb733
  | 1, 8 => 0x6db6b5b6d24920480500af9ae6bcb6dd680012b40fb4006c00f03c03b6dd68003fb40ab400b700f02403249e738e36e38cef9de6ccdcb777e38f83f93d249527fafff0ef3bc30000000000000000000000000000fff4692d97ffffd92f4bfffffc14b6df7b8e3ff78ff78cffccfcbf33
  | 1, 9 => 0xfe4ffedb6d924a924a93aa9002a8ebaf97f6f8249527f0fcfaeffbeb4b6297ffed4bff4bffdbff0fdbfcb6df7bcf3fff6afedfb7ddf8a7776db6b5b6d20000000000aa9ae6a8ffffffffffffffffffffffffffff249e738e36ebaceb8de2cddcb736249e73cf3fe38ce3cef3ccdcb732
  | 1, 10 => 0x2494200012000000000000902400249e738e36ebbcebbde2ddddb776492297ffc04bf54bff48ff0fdbfc492297ffed4bf04bff93ff0fc3fc0070000d874b6a480f030500c414ffffb7fffab6df27fafcfaffffebfedffc927ffd2afc95b7fff027fffff4212492ffff012048fffffc00
  | 1, 11 => 0xfffffdb6d2924a900000aa9ae6a8f7dffbff3fb6dfb7fafff8ffbfe392094a4028b495b7f0fc506519431c407c0b45db6ad80f030f10003c00000000004920480500050000148209024028249527f0fc50651943fff4212492ffff012048fffffc0092410800091c331c311d11210845
  | 1, 12 => 0xb6d633cf12ffff4bff48ddfdbf74492297ffc04bf04bff00ff0fc3fce79fa3f03a249527f0fcf0ff3fc349208430c0000000000022024088a69f73cf3eeffdeffffeddfdbf770360036dad02df036adb000fd80082090240286db56ff5fc55651957000bdedb6d0000b6dab7000003eb
  | 1, 13 => 0xffffffffffff6afedfb7fffae7ffffcffffb7db6dfb7fafffaff3beb249e738e36efacef9de6ddfcb77782090249286ff56ffffc556519576dbef7bef6e38ce38ce2eedef7baffffffffffffffffffffffffffffffffffffff924a924a93aa9ae6a86db6b5b6d20000000000aa9ae6a8
  | 1, 14 => 0xebaf97fff80240024a90aa8ae2a8fc0ffc9240fd20fc9524fff003ffe00f809000249525b06cf0e51bc3fffffff6fab6dfb7f0fcfaffffebfedfffdf7ffffffffffffffdbffffc0ffc9240fdb5fdb56cfff51bff00000000006d206c952455600157efbfb7f6fa249527f0fcfaffffeb
  | 1, 15 => 0xe38f97f278249527f0fcf0ef3beb0000000000492048050005000014492297ffc04bf04bff00ff0fc3fcb6df7bcf3fffff936adbddfdbe206dbef5b6d2ebfce9b560ffdff7fe92494a492dffffffffff55651957efbff7fffea6dda7fafefaffffeb249ef79e76e38ce38ce2ccdcb7ba
  | 2, 0 => 0x492297ffc04bf04bff00ff0fc3fc0000000000240524006c00601803e384012010249525b06cf0ef3943fffd6b6dbffffffffffffffffd57ffffffffff924a924a93aa9ae6a8b6df7bcf3ffffff3eefbddfdbf320000000000000000000000000000f3cfcbf93d924a924a93a08a2280
  | 2, 1 => 0x1b00124920000000000000ae4006db6b7ffd24bf04bff00ff9fe7fc492295b6c00000000000aa0ac2a8fffffffffffffffffffffffffffffffd6b6dbfb6dfb7fafffafffd43249e738e36e38ce38ce2ccdcb7321c707c0fc7db6ad80f030f10c43cffffffffffdb6ada4f93af9ae6bc
  | 2, 2 => 0xfc9ffc9252fd20fc9524fff027fffc5ffc9247fd2afc9527fff007ff000bdedb6d0000fedfb7000003ff03f0036dbf02df036adb000ffc00fff4212492b6df012048fafffc00fbefdffffdb6dfb7fafffaeffbeb0c303406c249204805000f10c43c249e738e36e78de78ceeccfcbf33
  | 2, 3 => 0xef8fb7f278249527f0fcfaff3bebfc0ffc9240fd20fc9524fff003fffffffffffffbfefbfff3ffdff7fef3cfcbf93dfffffffffff5ef3bd71450780f07db6ad80f030d10843418605c0fc5db6ad80f030f00c03cfdbffdb6d2fd20fc9524fffae7ff6c06b492400000000000aa9002a8
  | 2, 4 => 0xff8ffff278fdb5fff5fcffff3bffffaffffff8fff5fffffcfffffbff024002492d02df036adb00051800ffffa3f4baffff27f0fcffffffc3fff4212492ffff012048fffffc00ffffffffffffffffffffffffffff92494a492dffffffffff5565195700000000006db56db56c55651957
  | 2, 5 => 0xfff4212492ffff6db56cfffffd570c303406c200000000000a10c428fdbffffff6fffcffffe6fffff7ff924948002db40fb400ff00601803fff6b7ffd2ffff4bff48fffffffcfffffff6fafffffff5fcffffffffe38f83f0386db56ff5fcf5ef3bd7000000000000006c952400000157
  | 2, 6 => 0xffffffffffffffffffffffffffff00029492400000000000000002a8ffcffffb7dffffffffffffff3bffff6fffffedffffffffffffffdbff03f0036dbf024a024a93000ae400ffffffffffffffb7faffffffffeb000948002d0000b400b700000003f7dffbff3ffffffffffffdffbff7
  | 2, 7 => 0xffffb7fffaffff6ffffcffffffffb6dd68003f900a90009300902400000002492d0000024a9300000000fff4236d92ffff4bff48fffffd54ffffebfdbfffffffffffffffffd7e38f83f9386ff56ffffcf5ef3bd71450680007900a90000300100400ffffffffffffffffffffffffffff
  | 2, 8 => 0xfffffdb6d2ffff912048fffffea8da4bdedb6dffffffffffff651bffefbff7fffeeffdeffffeffffffff9240024900ffff4bff4855651954ffff7befbfffffffffffffffff7792094a4028fdb5fff5fc55651957fe4ffedb6dfffffffffffff51bff0070000d87024a000a030000c400
  | 2, 9 => 0xfffffffffffffaffffb7ffffe7fffffef7fff6ffffebffeafffffffeffffffffffdbfadbff93ff9fe7fcffffffffffffffffffffffffffffffffffffffffffdbffdbfffffffcfff6b5b6d2ffff012048fffffea8ffffffffd2ffffffff6cffffffffffffffffffffffffffffffffffff
  | 2, 10 => 0xfff6b7ffd2ffff036a48fffffea8ffffffffffffffffffffffffffffdb6bdfffedffffffffffff6fdbfffffffffffffffffffffffffffffffff6b7ffd2924a024a00aa9ae6a8f38fcbf038fdb5fff5fcf5ef3bd7ffffffffffdb6adadf93ff9ae7fcfbefdffffdffffffffffffeffbff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 112 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 112 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 344 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 344 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 344 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 344 then wireAt i else 0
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
  | 5 => 1
  | 6 => 19
  | 7 => 783
  | 8 => 638
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x7f6fc3d7
  | 6, 0 => 0xfde4b463eee37067eca4063ae3978517d65738ebd092358db717df84af807e2e932055d5674139a95bde2c914d862c734ce03dc04355faf23a0aeec532f7e86f1fc67da807060c4801a54ad0
  | 7, 0 => 0x175808f016792ffd166030cc158a5a4a1536f5a0152e337514a271321498103713fdc177137d159a13525e14130fd46b12f79db512468c3812373fbc12344f22122a5076120d0f3e11cfb3ee119b4df510c674db1067e67b0f944e600f6354fd0ed0b87e0dcbec5d0db699dc0d69f8b30c51f0e90c4aed7e0c33e2950ba175da0a8910280a57795009cbe13e0998f6710975d7d209717e6808ff991c085d631f0854b33407778738076ca8b506c574c406a58873064302cb053fd13905356f3f04c274a204bc7839043be55e03fd3d6703b6601302d6b59702b1e7b60285c8da0217f6ea01dd0ad401cb171100fe0bba00f7f11000e7463600ddacaa0041bcb5
  | 7, 1 => 0x2be83dee2b87e9732aee3edf2a97ccdf29f3164c295b61562911e8f828a985ec289e16f42891e9e228727a44283e12892839bed82822d25f27e6ad5c27b7cc6d27af3d6926cf67d3268b5817263606932616ccf425c807b925b8ea7e25771f2b24bed153245a8f7723bd7fd623aa1506232b1c3b231abb2222ee679722e2f89f22a62f7222776461226f8be6226f29782239875a21f97daf21811b9d214eb2f62141864720bfad6f20917237208cfc25202c095d1f989a2d1f4becda1df2033f1cbc460c1cadccc41c1b4f211b8667f21b0398801abab8251a15fd9819c2d881197651251931313f190d62d619011df918fa936918696a6817dcf0d8175e0d31
  | 7, 2 => 0x407d670a407c8821403b1c193fbe81843fbaa9753f61959f3f3928bc3f0b15ba3ea0d5ee3e9706b43e5784fc3dff59f23dd4e5803d6d90453d536e2e3c3132a73c1464d73bc25cb53b9803ac3b0067963ab1f082393070e1390a1faa38f0b755386bca8c36e9b4de36e2e5b53652973f3642a918363e06d335d2ac5934fe19b334d458c7342ef2dd33f4f10c33b070ed33a2557d336bcf103315346132dee43232607e9c31aae3a5318162f6316ec9ce30fdb59830e893b330e7574830be633530166e862fc3c1782fa1bc442f3605002f30353c2e44bd4a2e2d98992da28bf22d9ef2452d8598e42d4018832cf1b2a32cdd6e902cbc75032cb24ee02c1b6200
  | 7, 3 => 0x578522c357655bba5756bf3657070c4f56f9ffcb56b5173b560b054655e5f96d55e1adfc55cf12405476faa35463fdb55442c4755432c21153fe502253e2c52953ba1c825392541d533f520a531d9966529eb81251faa842513ee17650ffbcde50da350a50bff38b505c8c794ea8df604e04f6154deb8f024d4045134cdeec904bf7bf074bda97b44bd606374bcb926d4af7ca634a50ca294a3d53c24a38a5ba4a1e2fb0494dc8ea49485ef2492d725747bb4e75474f6aeb4669239345da05c44563981445553f88453a480944a83e89449cab7f446036eb4434ab204405252043c02be1435eeaeb4345d1d1427d6d0041add90841551bd74128b858407db9dc
  | 7, 4 => 0x7075e59c705096566ed607c66df22b9e6de78ef06da1d0876d7205746d25bd346cd6c8606cb71cf26c228e366bfb4b7e6bc734426b7f01cc6af45aa56a46781069d17f0b69031bbb68e3348068ca457668b22107679e9220679d2e7c6770f194676024b966cc12806602c52a63e0daa362e9a1cf62d1bbfe62ccf2c46275014361b8fef3615a5d37610e0eaf5fd6473d5fce97245f2c42f95ef6a0be5ef28c9d5e9287d65e2af37d5e21f32a5e0501665dfc1d035ddd122b5dd1ec855d81b6995d378f395d2738d75c8581a55c6f06355c19f3645c1131475bc1c96e5bb5aa935b4549cd5ae63bb05a3f1ea55a25d20559fde2ca5886daca5821f3d657e148c1
  | 7, 5 => 0x836a57f882649a2081c22b928159c9f0813db1b680e6c36080c26a0880b9fb4580b06233809a2239808fa23c7ff077797fefb15a7fd73f5e7fbbfeb07f16c98d7e9f91a07e36f1407ddef6827d6c15fc7d43dbcd7d3b79e17d13eaf27caee35a7ca5710b7c8e66227c1ca7b17b4e07a07b3c6fc47b2246947a33cbf27a2e16c279fe75a079a807f878af36c17897571878860f82784cd0287805485577805b8c775bb929771ff851768628ac7679e2cb764d160f7635c75675ef865375b2d7c675ab53c27567283f75336791746f70fc744c28c073fad5ba73a2ad457378819a7318b350731551ac729ab36a72378e61720bcf6a70dfdc7e70abd6ca70833a4e
  | 7, 6 => 0x9c5cfa4a9c5871cf9beccdd89bd8e9f99b78c7539b02a3d69a552cae9a383f6a99d39a8b999a02cc993a630598df513a97acbdb1979656a29757991a97457b0a96f5d51796e4dc7b969f2afe96908a20963681c895b7921b9329b468928f37499254013c919a97cf91607a009127c9dc91238f3e9113a2ba9110daea8f561c6c8f0e14ce8eec82708ee289038e112fb38deb1aab8d31ab898c3f7de58b7232308b4205528a98c17e8a6c67b389a81592894eb3d1882df267881bae098801cbff87ef607b86a5779886a4b7d686a47f5d8698f625867d885d867a8758864c545384912db7848f9194847212ed846c584a8422344c83bdb7d783b60a8a8386b1e2
  | 7, 7 => 0xadb2e3d5adadf1bbad977fb2ad89a750ad3007c6acf5c393ac9d4b7eac5bd2c7ac523555ac1dc4f6abe09f9faba21d90ab8d39dcaafa63baaa7b3ef3a964a337a8cdcb30a8b2df49a8b0567ea84c7657a81ac8e4a7f7c580a6d67604a651fbc7a637c91aa5b7b460a5b5c75aa52edc54a51e3323a5131d6fa4f402a5a4d3afe8a4cde5cda3fbf24ea3c6529da3b43106a2d4b0bba2b7fc6fa1d88848a1805d3ea17419bfa113d58ea0fc0317a0c97d869fd19a899f6208409f1a58fd9ef5815a9ee514879ecfa8da9e57715f9e3579fd9e176ecb9dede79d9dbfc3e49d8ab8f29d693aad9d6834e89d4c36309d1992669d16fe069d16f8909c7cc1539c71baa1
  | 7, 8 => 0xc19d0f9bc18604b2c1816788c1609695c0e45179c0ad224fc0aad342c066b090c047c27ec03691f8bfa849dfbf4c849dbda6d551bd67066dbd492427bc9c0c5fbc1796e1bbefa7a6bb907953bb8dba61bb364ee9bb3418a8bb119da2ba389469ba1b9cc9b9b1511cb908a40ab9042b79b8f8d12bb8f1c043b8bbdcffb89a4bd5b88be143b87796e4b8326cf4b7abe818b7a1f54db777c4cfb7599c14b739b4d9b72f2cf1b71603e4b6a008e4b665f7e0b6348951b5a4d64fb55e57c8b3dd09e5b398956eb2df2d80b2b73e45b1c24a7fb1a32fb5b0eb5c7fb0e010e0afc067caaf01e13eaef18a41aedcd46baedc33f9aecd5a69ae98a93cae500f21ae30b330
  | 7, 9 => 0xd723b091d6cee20ad633f60ad48c7846d42cda16d3984e2ad31ed56bd2fffff0d2f411f7d2a1eb78d1b7081dd1b12bfdd181916dd168923cd153557bd10f2d3ad0dc7e4fd02833bacfb91ec9cf64d7ccce9ae0cdce860bb7ce85770ace3195c8ce2a00c4ce143b7dcdf784aecdd1fc9ccdb98a2acd955fcccd679067cd3d5fe9cd27f3c5cc6437cccc446739cbc5e90bcbc0b069cb7526edcb67d928cb6777e5cb3d801fcb1388dcca299d24ca1b98ddc952a32ec8d5a967c87f4718c861f688c6db6c58c6b7e4fdc6ac3bd8c61e73d1c5ba0898c57f804cc57678aac4f17584c4a1cf13c403ad38c3455f8dc344cd9cc2cd0c77c24e5a2fc1ef4465c1ae50e5
  | 7, 10 => 0xe9608915e95de944e8bdf12de8a753b5e87e4c4ee7c77049e776c717e72a9f36e70ad82de6e9c486e6d02b6de6904ae3e6264571e603d098e5ffc96de5eb0704e5d3c32de5b081b9e52a800ee3e840e8e3d9d697e3ce679fe2a2270fe2443485e243d4c0e20e9720e1ed490ce0f8803fe0d06929e0c3e70de07c1c02e0656ffee02ea024e01c9ac7e0183b01df6a9961dedfcd84dedefa8ade2ff72ede096a95dda7b50cdd1950dedceecd67dc9f5b07dc71d6f2dc2f9540dc185a64dc16dd87dbef145fdb8828b0db640746db57c61adb126aabdacbd15adaa0fb9dda094ce3d9ec8cf9d969bdaed90dbaecd8c02ba6d8b3a6c1d860e58bd8034276d74b9fcc
  | 7, 11 => 0xfaa06856fa51a22ff9fde3c6f9ceb346f9a9375ef905cab7f8aa079bf8a2bf48f84907b6f7db01daf7cbc771f7aedcd5f766e720f6be1b59f6a942b7f6819ca5f64e45d9f5ef83e5f5cfbdb3f5a8419df494a606f43e127df41665d3f3e928d1f3cf99bdf2f19ae5f2a5904bf264f621f2426102f23eb278f1ee5b8bf180fe26f1797b3df0ffd9aaf09c7637f06e3af4efc08131ef7bc3b0ef55f99cef4cb20aef237065eefdf988eee42dfdeed5d4fdee9f484bee5ea42fee5c41c7ee587d50ed145c1aed0991efecc76811eca9b022eca061deec772b3eebd00131eb5b6847eb2be7e2eb2413bceb1eb0d8eb1b86c9eab87239ea5f4cd6ea267ae4e9e0f332
  | 7, 12 => 0xffdf9f6affb09ff9ff68985bff3d0c90fe6a0aaffde20363fd8d0b63fcef2995fc64b55cfc5978d2fc38c45cfc2a0446fc09642efb48ea22fb2c27e1
  | 8, 0 => 0x1398ef5013741cbf13172ba712afea60127e084312125046120700081203cd3d11f56dd811aa665d1133706110fb98ac0fd78a7a0f3fa5900f3ad1d20f0eb80d0e5a47ce0e2d22880e1ba54d0e0815b50df8ccb50dc84fe20dc3730b0d82bce40c773f860c0d30c80bfe0a830b0609310ab35a530a944c7d0a7c280e0a7b81a90a6e173a0a4627ff0a2c15650a165c04091c8009089092cb0833f08107db97c8074f518406f85203069910f8068a022605dedabf053879fc04d9263804c06354048b09aa0449746d040b579703c5ab7202c61e3b02b2e7c0029f3d0302211b0c01dbcf080163536b012c9525011ae94c00e490f200e34df100ddf2a300274461
  | 8, 1 => 0x2d85324f2d4e2c012d3e919c2c54b4db2b7606152b6edaf12adb030f2a709c152a4383fa2a134ad92a03bd0c29c14690299e18fb298a64c92946da27292cd5a028f77bf628c93b4a27b71d74279ef9052788a41f2770017727335ae826e82b012629e4ba254a64ef24ebbc022406283b23c8f7f12337f35b22e2f89f22cbe4a522a83ace224ab559209f67771fdcceb81f6c42e51f598dcd1f521a9e1f233dd11e4a28f41dedaf2f1d48f2521d29cf891cb620801c4f9d401c4f95081c21cf931b7a5e6c1b5837d81b23c1681afe2ed51aea0a4d19cec221194af0fa18f6971718d249fc182316f11795e8971783eafc168f19c1165c07191526407d13d5d671
  | 8, 2 => 0x43cc671743007ac44273a13c41bedf3841a5e61041579f7d4127055140fbaa51404f1c0b404bf1993ff68f7c3f96d4a93f6bf1183f565a033f3c68383f2f8ff33ef803273ebff62d3e95daab3d79f0be3d5b38783d4653de3d421e443cecc7523cc3a4413c82caf53c1a0eb13bef7fd43bec44403b772aa23b6203c23ac240543ab903833a9b4ae03a93fdb63a5d6d8d3a3de66b394fb8b4392c4c5d37839df3375cae67367490733665029135fd6649357b370535758c3a353ad8eb351f4ba5351f28e73517af45346eef69340a2dc333fa8a6f3380ffa732624d2e326090e231cd2cc23157935130f8a76830290db42efb36e42ee480802e8161812dc2dfc4
  | 8, 3 => 0x5d9313835d2be6265d2251fb5bc117205b642e405b4549cd5b0107145ab1743c5a04d7e25985c23758d9d4175709eed657071c3856f6dacc56d70d6f56cab3625628883b55802c59551bf51d54c439e7547a381d5398c6f2536d36bc530624a652d9dbb352bb119b5288adbf51e8ca485169f3c250a4bc874f47666b4f3dc68f4f23b3f54ee79c974eca5aec4ddd2f934d654bd94d625a1e4d4d1ae64d1f0d0a4d0926484c976bcf4c197ce34beff0934b8bd0864a80849f4a46c8134982a83a4881287348729a8748262bfc47fa03ff47e83f4847aa86504732c7a14719203d465611ed460f732745c4a49d455186bb451304ac44cc331244bce07c44a1f912
  | 8, 4 => 0x75835276757c98e975799391755088bc74a1af3c744b2fc67433b9e774202eff73f2d57473c806ee731551ac72ddcc4d723112c2712eded371219ea5709f29e0709007b36ffb47d66ff842d26fe334a96fdeeb236fc23a426fbcfbd86efb5b9c6def1a866ce1db266c7230226c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916b6945db69a020e9696c7d4d68cac957687be4eb686b79bd67f6d03567c38335670c27f9668492776673a3f3661c891c65ac0cb865a9e554658d4dec6589e6d0657e3cb1650d0185649c97a1640b0b2163e0daa3638c7ff9632cf89862e4a824623d59bb61cbcfb861ba2ea6611f4c955f0070025ec4e5225e46c38d5dfdfb1f
  | 8, 5 => 0x8d6ad0bf8d6196138d217f1f8c564a1f8bf9ac1f8bd5dd3d8af104c38abc432d8a80765f8a1e349e89e55ab8891d8b73890870db887d9a7e8870e3ea87d44ae6878f7c00878bfb77873abcfc86ef7c7886df1b5f866a8faf85618e7785096e75848e7339847d64f584515c62843c7a358245fc6c80f8674380bf2f29805cdfa18059a2528033a9f3800163fe7fd0a08c7fc58d287f3218677eb1fcf27e6dab6a7e5546467e22d36f7e1a41d17d7af2fe7d6c23487cd1c3137c35fc257be224367b34b1e67b0410d47a7d51517a73dcc57a72d5957a71e25979eac4a479925e6379413ee2789c2ad6775fe21d7703944876f5200b769239d87610422375a33844
  | 8, 6 => 0xac03c689abd1ae2faba72f48ab8343f3ab31a285aaa5def9aa8f5ebaa9dcb0daa9167427a8cdcb30a87d0737a854886da8249728a7b45779a787170ba7325707a6c36e48a693bdeea641cd3da637c91aa4c972f6a4219285a2bcd0bba2856c09a1f93924a1b7ccb99f7083209f665d639eb0b8559ea809f79e7fde839d99e6009d68ef7e9d5b548d9c702a6a9c2db8489af4a6149a6fb15599e605dd99d191d898a02c33988a940b96f806e5969dce7695f6170295a5e4029575775e9430861d9422854893ed392e92e0a5cc92b76c1d92586433920cf37f916cbbed90bdf7529073265d904481bd8fd5b8278fac9e2b8ebcff4e8e51afca8dbb17a38d8d8c8c
  | 8, 7 => 0xc57678aac520b378c51ebd74c4fea445c44606acc42f1e97c401c7bcc3c94e1ec35c2706c32161ebc31a71ffc29e68eec28895cfc25b793ec1c961a3c1c7c6d9c1a17268bffa6377bf932072bf604b5fbeaa9bedbea0b357be46a967be3cff8dbda79e73bd29a123bcb47917bc61b383bc493651bc25a7b5bbe65413bb3c7291baf6b536bac7e909ba6412eaba5dd02cba193071ba0d321fb9a9397fb917cd8fb91526ddb8d96746b8a6039ab89cf869b873dd03b6e1f9a3b6d8d75bb6ad522db68da774b5f3d32ab359fd8cb2b08fa7b2716118b066533bafe6373aafb0dd90ae97cbcaae42d19aadeac070adb40031ad59fbe6acd12ef0ac905a35ac0707d9
  | 8, 8 => 0xe48b24f7e39c45fae2b31bb3e2699555e1daa23be1b418c1e1424fc0e052c65fe02ff8c6dfdc66f4df7e4a35df632782df40a40bdd4e61d9dcae7700dbed03a1db22e5a3da3e4308da3bba91d8bf007fd8a058a1d886ad6cd85ec19bd85153c2d7202886d6069045d5a17579d5785759d56e1b5dd56a2110d4faffb6d4a43cbbd4a2d4acd422d79ed4029aa7d3261dd9d170931fd0a04b2ccf94320fcf3c511ccf2bfc21cf0f4546ce88a557cd8669b3cd75390ecd087d4bccf611f9ccb1442eccaea0ebcb56f0a8cb4cccc0cb0bf4d2cb078035caea6e3dcaada87dca247a61c88e04d1c7b2b977c77f12c8c749d4ecc6961c3bc665ab70c5d12534c5abd254
  | 8, 9 => 0xff86af3aff42f187ff1600c5fe2600bafdcbb131fdae81a5fd7c02acfbb7c077fb7f6cb6fa8ae9a3fa15893bf9e8ea12f9305a69f8213c27f7e6f7f4f7cc7253f6ba45b7f6b1a46cf65a6128f5cfbdb3f50052a3f4ea3e47f4d53b27f4a87c20f4985f28f3481209f2d2750bf29d48ebf1714c2bf16dda4df110d2ecf0fa02bdf0ec9208f0cb414af0ca0198f0c94cbff02010b5efced22eefa22a00ef7f5168ef56e089eda38237ed4cb68ced407379ec49cb77ec02065ceb2abf7be9ece1f0e9c11186e9b0e5b2e98d012ee955a311e90c618ae7b46f4be7919837e6dd75bfe646e807e5e6e061e5b9d19ce5b3348ae591dc4ae4f1973b
  | 9, 0 => 0xfbb07c3ff98822def4ea3e47ebbf6fd7dec9a6b6d292fa8ecd087d4bcbc2a3a1c2f82f95be137c31b2f317faaa179779a31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d3f2081f13dd5d1c1343d60ba227957f715d5932113753dcd12859ef0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x20084200
  | 6, 0 => 0x80000000000000000e1020000000000e04c9210c0c000000000200000000010000000000800000000000000024204004601520364b084a9818000021040300c2192606000000000000000420800000000000bb06482a6060000000001
  | 7, 0 => 0x8010d04880c000000000000400d52030000000002800000384100000000006000000000600024011018000000001000c222a406000581520300000000000000000001c0000180200000001210000000000038000000000c0000022200000000a10400000030820000000001c0000200206000000000400000000000001925080c0000000000000000000300000000038000e05480c00000000060000000000
  | 7, 1 => 0x3008a901800d805480c000900c406000000000400000000010001600880c00c422a406003248420300000010800011445480c000002c2060042109203000000000180000104410000001c2080000000003000000b0820000a03880c0000000006003601520300308649018010001880c000b0244060000000000002320a90180000000014000010220c00000000050000c011018001915080c000901440600068c9203
  | 7, 2 => 0x508200000038410000000000e004001220300000088800001205880c0000000006003250d2030002407101800000000080000000000004540a20300000000018001205480c0064804406006210520300000030820011500880c000901c406000480620300000000020001504880c00420824080000016104000000000280000000014000b01440600000061000000000002800000000080000014200000000e100
  | 7, 3 => 0x20005101800d945080c000c82440600000000040000020882000000000040064902406000000e1040001c03101800c102880c004a80c4060000000003000000508000000048410000000000e000000000400000000038000000000c006480c406006111520300000000020001904880c000000000c0000000002000240a9018000000840000000000060000000006001920510180000204418000000c2080000006103
  | 7, 4 => 0x20009101800000000100000000000000000000200000000038018845480c0000014200000000000400000000020009505480c000000000a00655002030000000002000000484100000022200000480a2030000000002000c905480c000000000e0000002100000000908180000000014004a81c406000001210000302421018001a05480c000000001000610c920300000000028005945080c00000000080001815203
  | 7, 5 => 0x6008000000000018000000000a000000000600000030818011445480c00000000040035415203001328a1018008421480c006082c4060000012100000006008000000038400000c824406000000000500000030820001a05480c006c908406000008410400000088800000000000c002a0aa4060032416203000000b0820000000000c000000000400059152030000000000000d925080c006a80c4060000000004
  | 7, 6 => 0x1b28a1018000045040c000000000000400c920300192091018000040441000000000000000000000000000000300000300400008c02a406004011520300000000000001201880c000000000000018152030003209101800000384000000000006004600220300000000018000a00880c000ca284060000000006000000000200000000014000000000a0000000007002000b1018000000000000000242080000000000
  | 7, 7 => 0x2300a9018018005880c00000000080031402203000000708200000000000004c082406000000e10000000000028018043480c000000000c000480e2030000c0110180000000014000000000e000000000600000000028000000000000001082000002815203001284a90180000000000000000c20800164122030000060080000d942080c0000202208000181220300000000000000000001800000000000025412203
  | 7, 8 => 0x28000a05480c000900c4060061095203000000000000000058410000000000c001540220300000070820011445480c000000000e000580a20300000420820000a03880c0000108208000000000500000000038000000000c002a0aa4060000000001000000000180000000014000002c20800000c01000000000002000c502880c006a824406000580220300004071018000000001800030144060004815203
  | 7, 9 => 0x320910180000000014000008220800000000050002c0310180000000000000000000e0000000004000000000180000018400000000000000000000040000000002800000000000000000000000481520300000400800009905480c000b02a4060000041104000000000000000000014000000000a000000000400000000000000000001c008220a406000000000300310829018005502880c00000000060000000000
  | 7, 10 => 0x3000000000180009004406000585520300032091018018121080c006480c406000000610400300649018001605480c004a12a406000180a2030000000002800d945080c0000022200000001110000000090820000645480c00000000000000000006000000000100000000014000b01c406000000000500000030800000004840c0003004406000649420300000000000010002880c000b18a4060000000006
  | 7, 11 => 0x21084901800000484000000000008000000a104001920a90180000000000008000c4060006815203000000108000000000018006c9084060000000004000000000280000000018000000000400000000040022a0a9018000000001400002022080030406203000000908200000038410000000c2000000016103000322a1018001202880c00caa00406000000a10400000000018011503880c00000000100000016104
  | 7, 12 => 0x14011018000000000c000ca28406000000000600000000028010d00880c000b00c406004005520300000000018000021041000000000060000000003001328a1018000000000c0000000000000000000000000030800010005880c0000202208003041520300000000030010003880c00000000060000011100000000000280000028400000000000a000000000500000000018018425480c000000c20600400c5203
  | 7, 13 => 0x3000b101800001044100000024208000000000000000000038009810480c000002420000000021000022a091018000000001c0003004406000000000500000000018009425480c000000000a0000000005000000000300000404410000000000a00611152030000000002800d942080c000000000000000000050002c091018000005840c0000000006000001110000000070800000005841000868144060046002203
  | 7, 14 => 0x3084a9018000000000400c422a40600000000010001407101800000000140060824406000000e1000002a051018019401880c000000000e0000000001003280910180000000000008000c406000080e203000000000380000000008000000000a0000000002000000508000000028410000000000c000000000600000000018000000001c00c2192406000180a20300000808820005945080c008c02a4060032412203
  | 7, 15 => 0x1c0a9018001904880c00c420a40600000841040000060080000000484100000014200000000e100000000000080000000018000000000a000000000000000000030010441480c0000000008001505520300000000020001602880c000000000a000000000400000000000000605480c008682c4060002815203000000000180000000018000000000a004001220300000208820000000001400000000060005802203
  | 7, 16 => 0x180000000000000000000a001540620300000050820001202880c00000000060005815203000324a10180000048410000000000800364152030000c0a90180000000018000008220800000121000002c011018001601880c000301c40600000841000000000000000000000000000000008003140620300000000028008421480c000000000a000000a10400000000000005905480c000000000c0065500203
  | 7, 17 => 0x322a1018001202880c00000000060000000007000aa0a9018001904880c000000000e003650820300000010800000000000c000020a20600610c920300024011018005503880c000000000400000121030002c0a9018000e05480c0000082208004000a203001924a9018000000001c000000000e000000000400000000020010043480c000000000000000000030018a0a90180000000018000000000c000580e203
  | 7, 18 => 0x18001205480c000000000e000000000800000000018010003880c000d02a4060000101104001b24210180000000000000100c406000000000500000000028018032480c000000000c0042109203001b2091018000030040000090144060000012104002000310180000000014000002c2060000101104000000b08200000000020000000000e0036015203000240110180000000018000000000e0000101104
  | 7, 19 => 0x240710180000000018000000c208000181520300024629018009502880c0000000002000010110400000000018000000000c000000000a003240a203001b00a9018001201880c008002c406000180e203000000000100000018410004a8044060000000000000000000100000000000008a22a406000000610400000000038000002841000000000060032402203000000000280000000018000002c2080005802203
  | 7, 20 => 0x908200000058410008001c4060000000005000000000280000058410000000000a0000000001000000b082000d500880c0000000010000000a100000240b10180000000010002a824406000000000600000070820018445480c0000000006000000000600000000018000015040c000902a406000008410400000090800000001840000000000000000002100000000000080000000008000000000e0004816203
  | 7, 21 => 0x28001625480c00c422a406006048420300000000038000602880c006482c4060046015203003000b101800000000180000000006003651420300000000028000000001c000002c208004340620300000090800009810480c000000000c0001802203000000b0820001601880c0000022200002509520300308649018005945080c006c02a406003540a20300032091018000000000c006c9084060036508203
  | 7, 22 => 0x208820000a05480c000000000c000000000500024031018018425480c000000000400400122030021a0a901800000000140000000000000008410000000000030019504880c002a0aa406000000000600000000010009904880c0000180200000000000000000000038019540080c000000000a00000000030019284101800c931480c000002c208000008110600000000020000000001800800244060000041104
  | 7, 23 => 0x90820010032480c0000000006000480a203001328a10180000000014000000000e00000000030031a0b10180000000000000c824406000180e203003188a9018001635480c008000c40600000000050002a031018001200880c00c002c4060041105203000000908200000000010000000000c0021085203000000000180000018400000c8244060000012100000000000280000000014000000000e00000d4104
  | 7, 24 => 0x5840c008c0044060002802203000328a1018019441480c00000000080005806203000000000180000028410000001c200004009520300000088800001503880c00000000060001815203
  | 8, 0 => 0xb0818000003840c000010a20600000151030000080882000000000100000000008000000000500000000018000015440c000001c206000000a10300000000028000000000c000000000800000061030000003081800000000100000000000000010d10300000000008000035440c000020220600000000040000007081800000000000000208206000001210400000000018000000000c000000c2060000000007
  | 8, 1 => 0x8a88180000058410000000c2060000002100000004a8818000045040c0000200206000000000500000000020000002840c000000000800000000060000080881800000000100000000006000000e10300000800818000000001400000822080000000005000000a8818000010440c000002a2060000006103000000b08180000000010000002420800000000000000009081800000000100000000000000000e103
  | 8, 2 => 0x28000000840c0000014208000000000000000090818000002840c000020020600000000060000080882000000000140000200206000000000700000420818000005840c000002a2060000101104000000108180000000014000000000a00000c1103000000000180000000000000000000c000001510300000070818000005840c0000000008000000000000000050800000000001400000000080000000000
  | 8, 3 => 0x200000000014000002a206000001210000000648818000000001800001aa2060000012103000000a881800000000000000128206000000e10300000000000000000000c000000000a00000121030000009081800000000000000000008000000000000000000020000005840c000002a206000008410300000050818000004840c00000000060000006103000000000300000000010000000c20600000c9103
  | 8, 4 => 0x80000104410000000c2060000000005000000908180000038400000000000e000001210300000000018000000000c000002c208000000000000000050818000000000c00000000060000000000000000b0818000004840c000000c2060000016103000006a88180000048400000022a206000000a1000000000001800000000180000000000000000000500000848818000041440c00000042000000000004
  | 8, 5 => 0xa881800000000140000210206000000000000000000020000000000000000000080000000005000000708180000000010000000000a000010410300000000038000002840c000000000000000c0100000000000180000000010000000000a000000000300000000028000000001000000142060000000004000002088200000000018000000000c000001610300000208820000000840c00001022060000081103
  | 8, 6 => 0x428818000030440c000020020600000000030000000003000000000180000202206000000a10400000000028000000000000000822060000055103000000308180000000000000000000c000000610300000050800000004840c0000024200000010010300000000030000035440c0000000008000000610400000000038000015440c000018a206000000000500000000000000032440c00000000060000002100
  | 8, 7 => 0x18000025440c0000000008000000000400000030818000000001000001802000000000006000000000200000000010000000000c00001141030000001081800000000140000202208000000000000000000030000043440c000002c20600000151030000005081800000000000000000000000000000700000000030000005440c000000c20800000000000000000002800000000100000014208000000e103
  | 8, 8 => 0x30800000000000000000142060000000000000000000180000000014000020020600000c910300000050818000001840c0000000006000000000600000608818000000001800000042060000000007000000000300000058410000002a20600000000040000000001800000000140000004206000001610400000010800000015040c0000202208000000e10300000090818000043440c00000242000000000006
  | 8, 9 => 0x180000000014000000c2080000041104000000888000000000010000000c206000010d103000008488180000018400000002420600000000070000001080000000000000000180200000000000400000000000000000001c00000242060000000005000000000180000000014000002a20600000941030000009081800000000180000000000000000e103000000a8818000042040c00000000000000084103
  | 8, 10 => 0x40881800001044100000000006000001210300000090818000005840c0000000008000000000400000000038000010440c00000000060000000004000000a8818000005840c0000000008000001210000000070820000001840c0000000008000000000500000050818000000000c00002122060000105103000004208200000058410000000000c000010510300000090820000000001000000142000000095103
  | 8, 11 => 0x20000000000c00002102060000000003000000000000000048400000002420600000c5103000000000000000000014000000000800000c510300000000000000005840c000000000a000000a104000008a88180000000010000000c20000000c910300000420818000040040c000000000c000000000500000820818000000000c00000000060000015103000000000300000038410000001c2060000000001
  | 8, 12 => 0xa88180000018400000000000000000000040000000003800000000180000024208000008510300000090818000000001400000000080000055103000000000300000000010000001420600000061030000000002800000000100000000008000000a104000006a8818000040040c0000014206000000210300000088800000005840c000001c200000010010300000600800000000000000000000080000002103
  | 8, 13 => 0x50818000000840c000001c20000000000060000000002000000000140000000000000000e104000000000000000000010000002c2080000016103000000108180000038410000000000a0000016103000002a0818000004440000000a82060000000003000000308180000018410000022a206000000000000000030820000045040c00000242060000000005000006008000000000010000000000e0000016104
  | 8, 14 => 0x308000000000018000000000e0000002103000002a8818000040040c0000128206000010d1030000000003000000000100000000000000001210300000000028000005440c000002a206000000000700000420818000001840c000000000c00000000040000064881800000000100000014206000000a103000000000000000000010000000000e0000000007000000000200000000014000000c2060000002103
  | 8, 15 => 0xb0818000002840c000002a2060000000004000000000000000044400000001c206000000000500000608818000001840c00000822060000000000000000000200000000000000002c206000000e1000000007081800000000140000000008000000000400000000018000042440c000000c206000000a10300000808818000000001c0000000000000000a100000000000280000044400000000c2060000000005
  | 8, 16 => 0x44400000002c206000009410300000000000000000001400001922060000104103000000508180000000010000000000c0000095103000000b0818000000840c0000000006000010110400000000028000000000000000042060000114103000004088180000000014000002c2060000000000000000908200000000010000002a2060000000000000000000180000048410000000000a0000016103
  | 8, 17 => 0x3800000000180000024206000000e104000000108180000000018000000000e00000121030000000003000000000180000000000000000e100000008688200000000010000000c208000001510300000050820000001840c000000000e000000000000000000038000040040c0000000008000010010300000000028000030440c0000000008000000000500000090820000031440c00000000060000100103
  | 8, 18 => 0x18000031440c0000000008000000000500000000020000000840c0000024206000000000500000808820000005440c000001c20000000000050000007082000000000100000024206000000e10300000208820000041440c000000c206000000000000000000030000021440c0000014206000011510300000030820000040040c000000c206000000000400000050818000000001c00000000000000016103
  | 8, 19 => 0x2a20600000000060000000002800000000100000000008000000a104000008408180000000000000002c2060000000004000000000200000000018000000000c000000000000000090818000040040c000000000c000000a1030000000003000000000100000000008000000e10300000000018000002840c000000000a000000000400000010818000000001000000a82060000095103
  | 9, 0 => 0x2000000000100000000000000000000300000000000000000000c0000000008000000000300000000000000000000c0000000006000000000400000000018000000000c0000000006000000000300000000018000000000c000000000600000000030000000001800000000100000000006000000000400000000000000000000c00000000060000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 7 s ws hint
  | 1 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 3 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 4 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 5 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 6 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 7 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 8 => checkCutEntry dom_118 roots_118 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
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
private theorem z6 : ∀ i, 0 ≤ i → i < 80 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_704 : ∀ i, 704 ≤ i → i < 714 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 704 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 714 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336))))) (range_split (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416))) (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512)))) (range_split (range_split (range_split z7_528 (range_split z7_544 z7_560)) (range_split z7_576 (range_split z7_592 z7_608))) (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split z7_672 (range_split z7_688 z7_704))))))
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
private theorem z8_464 : ∀ i, 464 ≤ i → i < 465 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 464 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 465 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336))) (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)) (range_split (range_split z8_416 z8_432) (range_split z8_448 z8_464)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 35 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 35 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366919384918245522294697684369408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105491__k11_aux

theorem PEqualNP.Outside.V_meta_105491__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919384918245522294697684369408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919384918245522294697684369408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105491__k11_aux.upper, PEqualNP.Outside.V_meta_105491__k11_aux.lower⟩
