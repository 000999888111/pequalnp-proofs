import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129836__k11_aux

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

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0x550f550f550f550f550f550f550f550f550f550f550f550f550f550f550f550f
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_21 : Nat := 0x330033
def goal_21 : Nat := 0xf5f50f0ff5f50f0ff5f50f0ff5f50f0ff5f50f0ff5f50f0ff5f50f0ff5f50f0f
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xd58fd58fd58fd58fd58fd58fd58fd58fd58fd58fd58fd58fd58fd58fd58fd58f
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xf5f58f8ff5f58f8ff5f58f8ff5f58f8ff5f58f8ff5f58f8ff5f58f8ff5f58f8f
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xf5f5550ff5f5550ff5f5550ff5f5550ff5f5550ff5f5550ff5f5550ff5f5550f
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xf5f5d58ff5f5d58ff5f5d58ff5f5d58ff5f5d58ff5f5d58ff5f5d58ff5f5d58f
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf0f0c0cfffffff0ff0f0c0cfffffff0ff0f0c0cfffffff0ff0f0c0cfffffff0f
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xf0f0c0cff5f5d58ff0f0c0cff5f5d58ff0f0c0cff5f5d58ff0f0c0cff5f5d58f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_13
def pairsG : List (Nat × Nat) := [(4, 0), (5, 1), (9, 1), (4, 12), (9, 8), (13, 12)]
def r1sG : List Nat := [4, 5, 9, 4, 9, 13]
def r2sG : List Nat := [0, 1, 1, 12, 8, 12]
def mpG : Nat := 0x3f
def pool6G : List Nat := [14349703839744]
def xsM : List Nat := roots_13.map (· &&& dom_13)
def goalM : Nat := goal_13 &&& dom_13
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb9ef265f8960cc0d69373d6444ea8e743fc525303859c938
  | 4, 0 => 0xb9ef265f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcd111ccc22220c0f300c0c2200
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1186673471d50d466883
  | 4, 0, 0 => 0x8c3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 14 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x2c9ff6534af4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1f9e065f8a00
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_13 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_13 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_13 goalM u ys) : RunD dom_13 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_13 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_13 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_13 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_13 roots_13 goal_13 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_13 goal_13 := by
    have h0 : isConstB dom_13 goal_13 = false := by decide +kernel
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

end S_13

theorem low_13 : Lower dom_13 roots_13 goal_13 5 := S_13.noCircuit

namespace S_21
def pairsG : List (Nat × Nat) := [(4, 0), (5, 1), (17, 1), (4, 20), (5, 21), (17, 16), (17, 21)]
def r1sG : List Nat := [4, 5, 17, 4, 5, 17, 17]
def r2sG : List Nat := [0, 1, 1, 20, 21, 16, 21]
def mpG : Nat := 0x7f
def pool6G : List Nat := [5519116861440]
def xsM : List Nat := roots_21.map (· &&& dom_21)
def goalM : Nat := goal_21 &&& dom_21
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x1c0b523a
  | 3, 0 => 0xed283f77da66e057d5f0f5cccec20fbcc52c894e11d50d73
  | 4, 0 => 0xda66e057
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000f2003288008800033cc000110011c8000300030
  | 0, 1 => 0x220000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x308330533573360305433023
  | 4, 0, 0 => 0x3053
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 22 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc9ffb1bc82721b
  | 0, 1 => 0x64
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4f7ab07f0a6c58
  | 0, 1 => 0x50
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_21 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_21 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_21 goalM u ys) : RunD dom_21 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_21 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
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
  scr dom_21 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_21 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_21 roots_21 goal_21 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_21 goal_21 := by
    have h0 : isConstB dom_21 goal_21 = false := by decide +kernel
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

end S_21

theorem low_21 : Lower dom_21 roots_21 goal_21 5 := S_21.noCircuit

namespace S_15
def pairsG : List (Nat × Nat) := [(4, 0), (5, 1), (9, 1), (6, 2), (11, 3), (4, 12), (5, 7), (6, 7), (6, 14), (9, 8), (11, 10), (11, 15), (13, 12), (13, 15)]
def r1sG : List Nat := [4, 5, 9, 6, 11, 4, 5, 6, 6, 9, 11, 11, 13, 13]
def r2sG : List Nat := [0, 1, 1, 2, 3, 12, 7, 7, 14, 8, 10, 15, 12, 15]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 4 => 13
  | 5 => 12
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd47dd427d43eee95b3874308b1703b099a070b5194c51dbf88e148145eb33b6359359c2e57c7af2f563491321f3844160ad95a9e
  | 5, 0 => 0xdb2daeb8d5ebc126c43dd8e29a7ddb1040208292365e6ce42c89b5bf2515589316bd3049129291b90fdaabe90c3cc1b2
  | 6, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000ffaaccccaa00ff00f0f0ddddaaaa
  | 0, 1 => 0xa0a0aaa000ffffa05555cfcf0f0ffff0
  | 0, 2 => 0xfa00fafa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x189404888a041c0af4188ae42812d41156d41882b4608a041956941a809441ca04308a44188204
  | 5, 0, 0 => 0xca04a00622ad0622808a3114095188a05aa0622814623940a3808a05008a06a1862281462281ea31140d5
  | 6, 0, 0 => 0x188a04
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc003e563663e14f8531eb36e7e56
  | 0, 1 => 0xc10be5607afe5606a4f9c3853fff
  | 0, 2 => 0xf853fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe483ff6b762800fc839e0ffe68d6
  | 0, 1 => 0xa3028c0037ffe05ca6fdf187ffe0
  | 0, 2 => 0xe4839f6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
  | 4 => 16
  | 5 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf8c973bedbc3c50ec840ad94c7d0175bbd39f22dbc66d40bb7f8049ba204fc8094a318a480d7527a7b9564e8591a840157e3d3b05157317715c7afe61085c254
  | 5, 0 => 0xfd8d7772ef2c2d88cb5d2961927dd4de72cf6ba861952de657e3d3b039f01725366ccbf522bb940807006be5
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8010085100000000a1000610002100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4db283a44688
  | 5, 0 => 0xdb6db6db
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_13 roots_13 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 7 := by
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

theorem low_15 : Lower dom_15 roots_15 goal_15 7 := S_15.noCircuit

namespace S_23
def pairsG : List (Nat × Nat) := [(4, 0), (5, 1), (17, 1), (6, 2), (19, 3), (4, 20), (5, 7), (5, 21), (6, 7), (6, 22), (17, 16), (17, 21), (19, 18), (19, 23)]
def r1sG : List Nat := [4, 5, 17, 6, 19, 4, 5, 5, 6, 6, 17, 17, 19, 19]
def r2sG : List Nat := [0, 1, 1, 2, 3, 20, 7, 21, 7, 22, 16, 21, 18, 23]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [20972644073472]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 3 => 5
  | 4 => 23
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc5a2b0c198c04d0b7edd70c3694f83d668d94d67
  | 4, 0 => 0xfadbc351fa7551e5f51379f6f34512b2dfd5357fd9968e05d7d361aac3d4497dbcaa18d9aec6463caaabb7fe9fbf615181929a437d35afa37a28b3776784440e5885da27530a5b1c413a91e33f1ac47f1df3dcc313e0678d11c09a29
  | 5, 0 => 0xfe4b2921e75ece4ed0b7ba929907ccfb8a1670c089d416e187f6a35c70ab5b186de027f76874ab80521f5dd5435130c21475c3a9
  | 6, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550055aa00880000ff8a008a0f000fff0000f000f0550077
  | 0, 1 => 0xf000c0ff00f0f00000ee00ccff00cc000033aa00aacc00cc
  | 0, 2 => 0xff00aaaa0000fa0000aa00a0cf00cffa00aafc00ccdd00dd
  | 0, 3 => 0xfa00faa000a0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8c33104861314c441988203
  | 4, 0, 0 => 0x14d234148284106094144294588264105264106074105e94735094120e341058945892345882741052a44246540a0e54
  | 4, 0, 1 => 0x165184585254008263106694b85164a85094105144
  | 5, 0, 0 => 0x20a136510509c2b8414254414246a0121234105a84a804141d00b1052820a1255164284adc41425401424a820a1275
  | 6, 0, 0 => 0x105094
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xca7c140fafc14f053c140fac3eb
  | 0, 1 => 0xc23fff0003f1cfc700e3f35b318
  | 0, 2 => 0xf35bc14f053cd6fc73cd6cc63339
  | 0, 3 => 0xfffc0c2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x58a69d0057e156507fea0af8162f
  | 0, 1 => 0xaf83fe0aa83bd8ffe0007a75b358
  | 0, 2 => 0xffda880aa829c0dd7ebf6efe3779
  | 0, 3 => 0xafda9c0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 26 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 26 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 26 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 26 then wireAt i else 0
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
  | 3 => 2
  | 4 => 18
  | 5 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xf51379f6590d09ba
  | 4, 0 => 0xf84dd9a9f2651495f0454731e7eb2735d895dbf6b98739f5ab9fd497960c0cc293ec3f5e7dc1a4d6785844d07638776c6e83e2dc4f46ccc43c6a8404319304d22475032913337068
  | 5, 0 => 0xc57cd5f7c2772336bf0ce86ebe8db99ab98739f5b9049c2fa7c90e059b50d43d6433215021d5ddca155da402
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x41100000184000002100000284000000000002004023041200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x8
  | 4, 0 => 0x1d992761b134d2
  | 5, 0 => 0x92492492
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_21 roots_21 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 23 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 23 → Z 4 i = true := (range_split z4_0 z4_16)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 7 := by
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

theorem low_23 : Lower dom_23 roots_23 goal_23 7 := S_23.noCircuit

namespace S_29
def pairsG : List (Nat × Nat) := [(4, 0), (5, 1), (9, 1), (17, 1), (4, 12), (4, 20), (5, 21), (9, 8), (13, 12), (13, 29), (17, 16), (17, 21), (25, 24), (25, 29)]
def r1sG : List Nat := [4, 5, 9, 17, 4, 4, 5, 9, 13, 13, 17, 17, 25, 25]
def r2sG : List Nat := [0, 1, 1, 1, 12, 20, 21, 8, 12, 29, 16, 21, 24, 29]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [14349703839744]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 3 => 2
  | 4 => 65
  | 5 => 103
  | 6 => 15
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x65d0cdc3045eb9c4
  | 4, 0 => 0xfc280f2ff5e544dcef378d12ed6715bae9186db6e2ff5543de1cde16dd81efafcfe6938dcede3868ced4719bc5fb599cc22a55d5bd415896b92172a1b87bd7b7b25d3a2cb137a21faf5de05cabd293b4a5564727a3c324a5a2d6fd7e9fa33eb09ae721d58aa6f91c83a5bf57808dee58805d31987f470f727bcab54678c066b1762f7fb2712c0b8070ebc3db61bbea805bc063ae59d33f7a577186d25457fcd24dc9dcd049b3d24348dadd4d47a05c8e4167a9a040dc2419405587ae3f0dc6953ddcca4936cc3d5b2e22289d2b8858de2a4331122a08d97525a081fd20bffdee1ca4ebc71b11c9451077dc420d3c26a90b2c29a0089f405807f86ad2068f434f
  | 4, 1 => 0xfee0db12
  | 5, 0 => 0x9fa33eb09ec18cd59cf1157d98a26d79970f67d59655067c92e8ea358ff037468e275d718c6034cc87d8698e872b0d7a811dd15d7fd233f27f536d997edeee25792a46016d5a5b5e6ccb58596b5a600868ab7264679d8ba767671f3d672bf89265d539a86464707c6454fde86138bc715f5c56ca5ea1f5715e30625c5da8b9f75b21cde1587392a5583d263b5599027254ad23c15457fcd252c4da504ea4f45b4c33281d47875a4e417734f640ebdf023d092f1b350483ec345d52aa30fed5382d9855e72d0e39b324d3f06924625d541fed79861e6f21331de5f1671adf1eb91a5c15b31774b8fe16993a8115a9f7671042a2e80e722b900e3afd620adb01b5
  | 5, 1 => 0xf8541508f39005cff29ee770f15ccdc4f0d483acefed94adec970ca8eae3534be75350d1e6e1bdbce6323d72e4224069e2a23af8e2823e1de0ee819be07d73ade0519974e0008ae3dfdf90eede4c6e6cdd6d13a6dd23de48db6c08b7d82957cfd7564fbbd57c7185d3c8b828d2707281d038b5aecafe4652c5ba8a7bc092525db25d3a2cade290bda8ca62a2a89ed4e6a755cab3a5de68bda4e6fa87
  | 6, 0 => 0xdc9a0b92d7564fbba05e836f9655067c95e373678ff037468c6034cc872b0d7a865805667f3a6b5974bc402657a08a914ea4f45b14d6ef530a23838c
  | 7, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x444444472323232c800c8020202020848484873330000cc00cc012121212
  | 0, 1 => 0xcc80cc803030303000000cf2323200888888880330033c8c800030303030
  | 0, 2 => 0xc080c0822222233cc88cc813131313cccccc0333303030000cccf3330101
  | 0, 3 => 0xc4c4c4c50101010cccccc822022202888888011111100888888833303330
  | 0, 4 => 0x444444ce32323230808080b3331111c0c0c0033223322888088801010101
  | 0, 5 => 0xcccccc880130013ccc0cc8330133010000c8cb333333000c800cb0302020
  | 0, 6 => 0x4400473323332cccc888b3033303ccccc0c33113311000c000f3332020
  | 0, 7 => 0x88888080000111100000c0f3333232
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x810cc20403
  | 4, 0, 0 => 0x4c2216409520b44c21ce4085207408119444d22ce43c82d1440120b408f2ce408b38d408c20b42482ca424520b408610a404920740861444
  | 4, 0, 1 => 0x2ce29144e420b404739144d220b40988cb40a22214081120408f20b40817de474220b408170e44c26ce408121a44c2184408121940985cb4
  | 4, 0, 2 => 0x8118440882e9408121641482d1408f20740881cd40852ce40811ce40811a844c22274046111408121c408f18440492ce408858d40819a54
  | 4, 0, 3 => 0x81227408738a40888db4bc221b40a221b404624440882ee40ad20b44c221a40ac20b44c221940482eb44e420740886cd40816ce4a828cb4
  | 4, 0, 4 => 0x2072914
  | 5, 0, 0 => 0x220729020482f154c220b115309820b50012ce451308620b50812ce95530882c7508120b797008120b508120b85530882ce50812232d6f08120b508120b515308121b5
  | 5, 0, 1 => 0xa20481d4120b391508118b39420482e550812c7394008f20b400220b35000812ce4cc204b11750812ce50b404b39640812075cc204b39420482e054c220b6d42c812075
  | 5, 0, 2 => 0xb40482d426012c454c220b35420481de54c204b394120b111508118b11580482d150130881d02d8120b508f20b11411882d1508198b394204b10e509804b394120b1d15
  | 5, 0, 3 => 0x204739130888cb5bd30882d530a220b50812262d420482c4508120be54204620b50988882d420482c75e020482d420482ce5a930882d420482f750130886d02048a0b5
  | 5, 0, 4 => 0x8120739400812074d4220b297508118850a204b39750812075cc220b297308120750462482d4008118440082ca45120812ce5001207450205f20b508120b6d4008b38a4
  | 5, 0, 5 => 0x81188114204810750980481d421882ca50861482d4220b1ca508120bed4204620754820482d420482fa50b20482d423c120b508120b354220b38a501308b39220482d15
  | 5, 0, 6 => 0x205f20750812172d6a08120b54c20481d4008121b49020482d4220b10a5
  | 6, 0, 0 => 0x882ca40020481d1308120b508120b114260120b50811882d420482c7508120b394008120b4d420482d7308120b500120b45000812ce40130882d0288120b5
  | 7, 0, 0 => 0x8120b4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 34
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7fffce103420d0bc08ce13cbd
  | 0, 1 => 0xcf1bc8c01cff8cff38c7bf020373
  | 0, 2 => 0xd0bfffff3bcbdfe33c8c0fdfc08
  | 0, 3 => 0xdcc031ff3bf8cfe30000ff3b3f7
  | 0, 4 => 0x1cffcef233c390c03fcecf18000
  | 0, 5 => 0xff38c39cf1b3840fdffff31ec342
  | 0, 6 => 0xc7fffff3bf8cfdef3b53023f4a
  | 0, 7 => 0xfd280310213fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x56c6b7e8c42a40fb07e60ce4013e
  | 0, 1 => 0xef4148f003eb70a938c6fa982b70
  | 0, 2 => 0xad42a4fef415bfffc3eef067fee1
  | 0, 3 => 0xffc4130ffc220ea9015b0a903bf0
  | 0, 4 => 0x56ffecf003bff1adc3bdea901481
  | 0, 5 => 0xfff842fefc3791047bff021baa60
  | 0, 6 => 0x1087bfef9bb79ffdc37b1103fe60
  | 0, 7 => 0xa900191023ff7e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 60 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 60 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 60 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 60 then wireAt i else 0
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
  | 4 => 76
  | 5 => 103
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd7564fbbd4b9a7e8ccd42af2cabfcafbc5148380c21d08d7b9efcc6bb6fa207db581b5a4b508aab3b141970aae6c6373acd15470abdc4df5a89ed4e6a59a0422a4e6fa87a11217d99e3137b29c19d862907fab7b8d617275865805667fd20d8c7f536d997c1e70a47a933d3076b411c56d1a8ffb6bdee9d66a56627e65d539a860434cb557a08a9157383a04509bf2c44ea4f45b4b344996471689d845790a6a42cd2eda42b5c1603f36262e3dba06133d72058939d198a439a59195371dbed33582afd03431cc9b2f9a75032f9101c62f385b672d9855e72aa9a6bb28903baa240d5f7b1fed79861ce8a8c21612cdd514d6ef53115257670aa0654303026e7d
  | 4, 1 => 0xfad2a15ff8d54c6bf14a706ae7335a15e6bd62c1e484657be06d2738df49431bdde9d29fdd23de48dc9a0b92da8a0e89
  | 5, 0 => 0xb3bd1ea2b2f355c8a751c4d7a05e836f9ea60d029d29867a9aab6fa89a1812d995e3736794d457029013e09487c62a6a8658056682d8f1857f48ef0b7f3a6b5978434fda74bc4026742edb5c71a7089a7184a9af6e720ba56d83bfcf6b7d44eb68219fae6611a2a56576756f64e0fdab606589b860434cb55f34c8dd57a08a91549bb9cd509c179c5082f0844bcea9d049c8cba14604c55143d60cad396a24d93546dc0e33ca33e0306e8ea3300320372e4aa4b62d2deca02ba87067268e8ec024f9d45322dd56c4212d605f1adb618f15b9b03a159ce3aa14d6ef53141b98c50e367e880db955460c22fba20a23838c05ccc9c804bb68f7033b2a130252079a
  | 5, 1 => 0xffeb22bcff9329e1fd0c3dcbfc90250ff9fc2ed8f9b42e4ef938c341f6a0899bf69793abf35fe798ee27d0cfecbbbbbeec73bb34ec257993ebdc1928ebcae0d1e8a74740e6fc5853e61f747ee484657be0234de9df04d5e2de5b708fdc9a0b92da8a0e89d25e80b3d254f69acaa6c8bbc64dffc3c5148380c43a9397c00c81dcbffac222bcc98ea3bc7b8f40bb2303d7b91fea03b6fa207db5df4800
  | 6, 0 => 0xdf04d5e29d29867a6b7d44eb68219fae64e0fdab43d60cad2e4aa4b6
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4110185100801010610180100021010a101021000000100000061000a100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x25971392507648646227565101143210
  | 4, 1 => 0x4267275248418344870a2138798420a4
  | 4, 2 => 0x2a3613231133
  | 5, 0 => 0x2223322508843133223a322822133622
  | 5, 1 => 0x3213331034233b623232352333823242
  | 5, 2 => 0x38263232232235223322232222360624
  | 5, 3 => 0x3533323
  | 6, 0 => 0x2333223
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_13 roots_13 5 s ws hint
  | 1 => checkCutEntry dom_21 roots_21 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 65 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 65 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 103 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 103 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 15 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 0 = true)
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_29 goal_29 := by
    have h0 : isConstB dom_29 goal_29 = false := by decide +kernel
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

end S_29

theorem low_29 : Lower dom_29 roots_29 goal_29 8 := S_29.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(4, 0), (5, 1), (9, 1), (17, 1), (6, 2), (11, 3), (19, 3), (4, 12), (4, 20), (5, 7), (5, 21), (6, 7), (6, 14), (6, 22), (9, 8), (11, 10), (11, 15), (13, 12), (13, 15), (13, 29), (17, 16), (17, 21), (19, 18), (19, 23), (25, 24), (25, 29), (27, 26), (27, 31)]
def r1sG : List Nat := [4, 5, 9, 17, 6, 11, 19, 4, 4, 5, 5, 6, 6, 6, 9, 11, 11, 13, 13, 13, 17, 17, 19, 19, 25, 25, 27, 27]
def r2sG : List Nat := [0, 1, 1, 1, 2, 3, 3, 12, 20, 7, 21, 7, 14, 22, 8, 10, 15, 12, 15, 29, 16, 21, 18, 23, 24, 29, 26, 31]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [29803231051776]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 10
  | 4 => 231
  | 5 => 805
  | 6 => 832
  | 7 => 182
  | 8 => 15
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfe1ec47ffbd1d2dbed7d17dae903dce5d6a1de22cba66321c438acbdb8ef358f4c32c314248871ff
  | 4, 0 => 0x4fe63e694f7774454e20eb314e09b84a4b596fc54a749e804a70220948656a064626167643ec328f42441405404c7ccc3fc957b23ee7d11b3ed8aff13c9dc0de39fdeed639c16413384b478a3764dacf3443faf0339f836d337a4fdb329cca6f326b9df5317760ec2f691d7d2e168ee82da9ac052d0d7ceb2cf6946b27df488d2742a84a272d1f0824c7d61423d586d9232e82fc20ac92ff2032cdfb2009a9e11d2a27b31d25ae601d2275031c0ab9f81b47ae67130baff2124c8c27101ea1791000fc490fcfbd8a0ee2fc040e4a08f10b5686130968b3b407ec55ec07762b5a06a6fd8f0694fcf805e7d9c405c6cb2702f9a6b5028ba40002569da801535602
  | 4, 1 => 0x96e7837e966fd305965880bc96035c3a94b0871f933775f39127f5d39109fbe490d41d68909f3203905167e08feaf5778fb84a278f765f288f42092e8cda51f48c75e2e28bcea39888a69cd68893a99d8730eb2e869f64c68654560d850d508c7f05ada87e6eb0f479efa3aa79a8e9a0796d82c0792887dd78fe653777cb3a1b775734b674d236e674852dc071ad1cc671139a016f7430fe6ef8ddbc6eebff156e44ce7f6c9dd8b86c99b2d46bfd12916b1a4b776980f07468207b5d66af1ce9657519306562a47263030e9961c859ef5d89bc965cff180c5c7971d35bdd2ca65a7fcd4d5a1af70b59f4697457c0cb4d57afd95856906b9d51e62201504b14ab
  | 4, 2 => 0xd514072bd4700a5ad41dea87d32b40f5cf7a294ccf3638c4ce6e6235cd66a447cd3092cecc0f4b53cc01a84ccb643732cb59cf0dcb155343ca1b7639c8c0af93c6c5b62fc636af42c61a4b62c5e9fb30c478d7c2c3c017efc29098e8c1ccefaabfff9ccdbf136924befc16dbbea023cbbd541d3ebd175176bc6b28d5bb14c9aeb89e5045b7385ff7b5ce0448b5197901b310559eb2281c99b21906bab1ddfc69b1952917af3f9ff3aeb0174bad50bbabac68c7c9ac289823aad3ad94aaaa1522a9dd0845a91de47aa91d6521a82614eda8009e15a76da027a70ecb57a4c30e28a44396a9a3ebe8c2a2a22309a04565ad9d26e0829a8e5586992a032397e33ef6
  | 4, 3 => 0xff01f482fe3c85f3fb8431e7fb781ddffb4bc04afa347778fa1e45aaf7f51cdbf75f5d92f75a9cc1f501f5aef42de5b9f390dd43f360976cf1f401d2f1998b4ff10d2d9df0e4d622ee1402fdec280a6eeaaeb336e90aa291e8f82701e89c6ae8e59400e6e4d5d3ebe450aa7ce24bca33e1b390f6e093d1e2e081fd3fe00b61b8df41168ade36b4b9de34c595dcf76ec9daa11b49da45eee8d61e6822
  | 5, 0 => 0x13034a561278d2a511e364bc11cf863c11a43f79106cc7b110181f590fd056ca0f54a4a80f4aec1f0f0f604a0ed70c200e609ab70e1a3a210e19dacc0dfb76260de970f70ddfb8610d4ba8fb0d0bf0690c02950e0baa0bde0ba19d6e0ba064d10b27d4d20a760fc30a69a6d40a55d2570a094c2509aa077d09675ddd08e6724208931197086ae9ce07c2485507805d5606e5284a067371c80664dd65054d0c8f04bfe0c604a56bed04a2537e047634a504298f1e0420c90b03e5817f03dc8edf038ee03e037cf788030610f002e0f4b302b44e520293c011027184c2020ba7aa0202955c01b9554c01a3237e00e1d1e100c5a54d00a1a1230057bfe30008a88d
  | 5, 1 => 0x285511d92845c6d8283170d328142b2928036684278e87b52742a84a263ab98f25339a87251cab19251543f624e04f1124af058724aa8c34242ecdbc242a6619238f97cc235c04c72359a2d122f5bff522f446f722d7a8b6218c18a721705e681fc1d3e71fb49f011f6129ee1f0266311edc733d1ebc254c1e11b1481d3802f81d2275031c89754b1c7cd1bc1c727d8b1bcbe60d1bb999f91b28fcef1ae7f2771ae4c5041aa69b011a6d3b741a4ddf3719dfb35819d31ea718afffba1867477117e49f6317a37f4d1786785e16f4f06e168f94941680c0cb1672f65315d65610158cc56f14c3103913edc33013dd447613db1dcb13b205631398f949135feede
  | 5, 2 => 0x3c5e645a3bf5954d3b4b56f23b2461413aa925a63a7043db3a5421ad3a21a8433a0c3fe93978e33e38fc3ec038eefa6c38321f26374e4444374d877a3731f8633715b60d36f917cc35fb5d5735e20e643547606f350a5bed34b9c43c348d5dd634762f68346e918a3347c8873337c3bb32f964be32eee73732c033c2329f10ac327fe0553214012f317760ec3136a7b630fb2c13309e40d2305955492f8f2d3e2f7999242f42e0492f1507b32ec7861e2ea77e992dec927d2d62e7be2d5762692d0a17ab2c88b6872b90aa272b3323bc2adc31b82aad69c02a81aee22a419e872a39d8e829f2270c29e34f3629112bdf28d3511a288b7b20287f4203286b239c
  | 5, 3 => 0x520c2a035138768a51067270510340a650b3152f50a4a988508e74b3505acf185051f0285042507a5032f597501277144fce5a3f4fc4f2f54faf070a4f7c0b0b4f4acc4c4ec06ed84e20eb314daaf44a4d0b78bc4cb802194c630ab84b0161894aeb61694ac659724a5f649849f68f6049f0ac95496a6ef24938d71c486f229c4848319847d15aa047036833466ff0e6466caeef465d8dc54659bc1145f49da444f32e6844ddde48444f08a244229eb243f61cb5439998a0434dfcb74323b30e430bdcb9422e521642160b5f41ca544d4197fbe84182ccaa414641e740b6a8c740a6c659407cb05c3fb821433fa38e723e78b3923e75ceb23d6c7c5d3cbd0686
  | 5, 4 => 0x6d6b92ed6d4dbaa76ce712296be1250d6bac47076a76a43b69ff4ac969767bc669570211694d37c3694c764168b9bab76823b5bb67e8996367cfdd5065ede77365cc0b8665ab117f653f894a64ef2ee66429fd6e6396dd846371de34634d69e8631fad04630be3616204ab2160ff63c85ff0137e5fb7ad455fa25cbe5f8f69855f34b72c5f22496f5e9a1d9f5e77b4d35e68f8e85e2cab165e1549715deaf68e5d9b24ae5d2329f95d17149b5d13b6025ca0bd225c29a5585aed23d95a77091c5a23ed0e598817d65883ee9957cff27f575b68a056fc521956e32b475646bb6a56143a70560ad319559e61e254f2ed19546615a1536a15ec52defd60529a22a8
  | 5, 5 => 0x85b830d785af3690858ddeb084a12c82843249a183a06191839f395b82f9c52e820f06168174817e81162d9480f2609480ad65b180882e648082b67d7fbb7be67f5017ef7edc128a7eaa5c0a7e5041ff7e1075357e06a3e07dbee1377d1a5c4b7cc7a6677c5714ba7c5005f27c07f1c17ba7bd3a7b9f5d367b5d72c77b1d93f57a3dd2e8790f7c43789877d5785cc54677f22e0277c1e1e1779da17b768c42537618c110757090dd7552b3027533128c7513bf90750567e274e3036f7406e9fa73ab3468738a28957381f065730b7e8072e5a3a972d717ed7290700471c481f2717304987069cad0704b146e6fe3f0c06f23e7886f130f7b6e102b2b6daa49ac
  | 5, 6 => 0x9abfa8a09ab00bea9a3e81e99a37d8b999ed02c9999510449986fbd09924b5269901768398ba895e98adc3f498047015979967a79772f976973d27fb96fb3cfc96c6e702969dac6d964a2cf5960f290c96014ded95d61b8395b8d675959be3b3959697be94f039cc94cdd3f594b0871f94698f0c944fdd269418398e940ad9659366e8bd9353816c92fdbeee926ac8c39258b33391bf498791b1a64a90d41d68903f38ec9009c9478f28dea78e790b528defc7918dd933e18d5d34da8d4029b38c97869b8c922e608c43beb88b90a9138a578ba88a0c158689f0348889c56b9289724ef68922034c88c9064c8890e8ff87a6270286e8bc5d86d0b248868a8b7c
  | 5, 7 => 0xaae542fdaa8fdf7aa9a9992da9649114a94e46c9a8cf2e14a8a67e2ea897c38da82c487ba7df6f29a7be08e7a76cc3cea6fca88da6c56edba68b6779a675e934a631f8aca5ebae33a5e405faa52b6a6fa4c30e28a3d227e6a2ef4200a2e61f19a2e0b644a2a8e950a271bd24a2558ef5a23dd3ffa213335aa1bd23b2a105416fa07cebf1a0739918a0619e99a05b26d89ff2b58e9fed8f179fcb50609fbcb6859fadf0039f90e4dc9f74e08b9f198e279e9e3ae59e3bf4849e0729389df346ec9dcd318e9d9195069d883a0e9d5a9bd49d326f2a9ce5bb189cad7a959c90b6399c3cc5ef9bfed33c9bd2f0649bbce83d9b583b689b026b649afc758f9af6b1cd
  | 5, 8 => 0xc00d1bbac0066279bfbcabddbfa3e647bf4e0c3abf32d73ebe9598e8be4ea23bbdd955cabdc95912bd52e21cbd23942dbcdb2072bca99acbbb4c6a64bb46ac9abb2e1d28bb086822ba2afb24ba0d1d49b9f7e4f8b9ed1f43b9ce9e00b9c59f4ab9a90109b9a83414b8af50deb84492dcb7e7217ab7918234b78a7be3b6c47dc7b69d806bb61b1d8bb53274a1b4d5997fb4cfb27fb49e5b07b460e046b419e999b34e2a0fb2c79f6ab2a667d0b2479386b20178b6b1a258c9b0a242f5b06129a5b018be9cafe6ce8baf68b514af389fc4aef27dfbae57b034ae21d615ae0fda3aadebb4f7adb5a750ad1621a9ad00c713ac47ebfcab841c45ab3db8faab0d4685
  | 5, 9 => 0xd1245a39d1066287d0473ebcd01a40c5d008a5f2cffe2233cf8693d7cf3358e9cef16deace565ca9cdcc90b2cd92ee9ccd837093ccf07a68cc36b1d0cc32ebbecb8b1c8fcb71ec33cb44f5c3cae83387cac4ea91cac372d4cab26786ca955ad7ca5c5754ca54f603ca41d45cca2e0b75c9f1647fc9c4198ec9a8d78ec982c4dcc951cd7ec8efc1bac8be1d85c8848031c8838a95c7e2e67fc7e0960ac779518fc74e8b61c651d1a6c649b516c615302ec50fc2e5c4ef9d36c4775c4cc455e448c42554adc3f006a9c3d18329c3b47802c3a7b4f1c34eb7f1c26a6f74c243452bc21bda1cc1aa731ec1a7d619c184351fc13753f3c08f6d07c034e835c0232e19
  | 5, 10 => 0xe05f135fdfd0100edfa32022df6ffbd2df4991e5df48bfcddf3cf48edebe58aadeb23f92de9f388ade61ce18de4f7a8bdd5eedbedd1c8949dcc385a4dcbeda5cdcb2562ddc98e4ffdc8efc07dbf96971dbd38005db77b6b4db2df3b8db1580a9db01b63bdae7503edaa7e615da7340bcda33a1a8da32dad5d9f5669dd9f30272d9d64314d99f468ad96a0befd92c53bed8c9961dd8c1a629d84f15ead7ca12e1d751d205d71e8dd4d6b2aa20d680fc73d66b6a72d5fdb46ad5d38f7ed598efd4d54a0be5d535bd8fd4ca1379d3aa66cbd3942927d3868620d36eda95d30d29f5d2e91506d2d1f7b4d2a4b245d28a21bad2863ec4d273ddc7d23a8627d19ec763
  | 5, 11 => 0xf5b5d994f4e36bd8f4bd2ea4f43ceec0f3ace842f382a792f367a1b7f2fafdabf2c0a7a0f25b4bc6f23ead85f1a2b6f3f0b9efe3f08f8065f07d04d5f0466381f0150e22f006a43eefff59f5efb42743ef8634ceeedfb730eecdc34cee8ba89bee893ed1ee3e19d1ee05c97bedbf07dfed8b0929eca76d63ec5ab1bfec1085feebe84998ebe3d68bebcc1063ea97e1fcea2523e4e9d681a2e9a88f7de9a4b474e898f33ce818afb6e806db13e7ce4c40e7903f8ce78678b8e7382803e72c276be6ff1759e6c3b4a9e68bbedae6853741e609cdeae55797bee4b4aea0e47c4c9de429f59fe3dcd10fe39aa792e35a5f21e225f91de1b23c38e13a8640e064739c
  | 5, 12 => 0xfff7132bffea9236ffe8876fffcc541aff754edbff3bb26efedb95edfe77259dfe5734cefe28def0fdddea48fd972370fd2d44c4fc3eb926fc01bfb3fbfa0f87fb75abb2fb4bc04afaedf134fa84aa48fa417c03f91e6923f9146fd2f9027beef8a6dd69f8920b71f85f076ff83a821df8195f07f80c9279f80a56b0f7fc69eef7a852e7f72e8de3f70569c9f600c905f5c25a89
  | 6, 0 => 0x15397972138772e2132542a512ffbc4a12b8615112a8ee7711f700f711c976d111ac64ea11a4e58e11a013d910af3b900fab6f6a0f690af50f0a69570ea7aa9b0e6a061e0e5581ad0e2db84b0e1175f50df4d7b40d7021030ce989c30c4320570b891dbe0b34ca090b062b510b04c0d009f6629609c74d51099ad094097ba03d09706b10088bed700873611e0856e6770832679e08267ef7079a00ba075131ee0716952506eb4e7b06e8a75906c090420696a89d05aa64540578eca70559aba10546449e053c97140525ea0f051e6fe40504599f04ba366c04784b6d03c1d05603869d870384766f0293c011028c6a0f027cbc3401a929a8008759c200231c8f
  | 6, 1 => 0x2749cbd92746b1bb27092e3226f90e4826d4a99926a7362d2677caf326468c342640cd66251cab19249b183d24146bfa23f75b5f2346e14722e05a1222203dfa2200a8ef21fd21712164912c215b2480214bc1e121109d8a20462c591fec25451f6ae2841eaa77ff1e8bef141e1472681e059e9f1d8a038e1d557bf91d11a3431cec3c2a1cebad9e1c9ff0f71c5b69bd1c47ee0d1c401a721c0c14c41be11d8c1bd99e301b8933b41b8521741b72a1041b6f9ca41b4ac88a1b4229b81ae126f51a2457ed197de8f81968429019291d4d18afffba18aef6d218147103180e40ae17e28e2a1791d0991773a96916dbe4e815d51d7315b1772f1560a95e155c7d9a
  | 6, 2 => 0x388d470638386ec0378c1b0b37540943373ed04d36ebd366368b17813618cef135c562c93564b8d0353df0aa3515593b34e7c59234e6b676347d1d46346e918a340d945b33be143a33a3cea3339c7d0a32dd3ee93248e3cb3235091b31f5e56f31e8e3c1312dc6ea311f3b2e30c1ffdc30adda622facb0e42f8de88d2ed1494c2ec7861e2e4bcf092da03c8a2d56fdb32d2a35522c9a21ca2c4ec3cc2c4aca1d2c2b7ae22c111e9f2be4164f2bbc57212b9f6cb02b7976c32b25634e2b0f472d2ab1f8be2a7924cb2a4864a42a0db92029f68c89299c2bcd2995e29029112bdf28c0a7b6283436722802325827e2294927de7b3b27aed51727a80995278a349b
  | 6, 3 => 0x4c780c3c4c630ab84c5fb0ae4c4e72ea4c2ed2744c25c57e4c079e4e4b7afa894af7a11e4ac6e7464a9023c44a8ba5e14a346a574a31210f4a00aee549f33c6049ecd9e549ac97fc48d26970483b869b482ba42d47ad376f47a8c8d847895471476a423f4746d456473cff1746261df4460ecf6345ba7bae445df9d143e2d21143951abd433e567243164a164309018e41d89894418dbb0e4172ab26403015f93fc898b43fa421893efa01d13eb4bd733e9a93e13dc91b5e3da0d34f3d8ece203d6c7c5d3ce0bf9d3cb171303c5ca76f3c123baa3bfb0d3c3bf165523abfd7ba3a85e1593a6d9e1c3a33b4c03a23ee80399a8702395e67b738fc3ec038d448ec
  | 6, 4 => 0x5ce473a75cce308e5ca5ef9f5c899e985c865a945c2e13b05c2992345b94dce95b3607505b1505705b0f668c5ae4feb15ad10ee95abc673f5a52c6e959fe025d58f75aed588b504458135287580fb53357dfacec57c01030579754e8577b86cb57715f43575338135731a6be56685ecd550c351d54905690546922f953c3664f53bfceae53bac77d5382dcac5334a8775307221252703f3d521953dd52058bfa51f95b0e51e4426c51be0d135179480251758a6950ef4cc650e04cce50b0460f5086de73505e32f45051f028500b3c2b4faf070a4f58852e4eea21be4ea169a04e9961634e877e794e4baecb4dde99e54d8640f64d5e02cc4d0299cc4cceb44f
  | 6, 5 => 0x767716f7763ce70375611ce674ef06d474e1753d74a13adf74833b717253fb50723393ba71f09f2f70dd6c9770d154157090d02c702a957e700a2dd56fce63d26f71e89e6f6d77376f23e7886da696d66d45ecdd6cd1db6b6cc4671e6c9e131d6c1c88aa6bd84e7e6bac47076a93e6d56a68187f6a4e82cf6a32628968d4455768d180ae67dcaf5867cfdd506791bfc76774f1526718c22366d7558c66bb13366696d044664208c666249e8f661efb7365d5753365c9958b65b193486594f8d2651ff01964ecbd9864259af66421dd726415375963f4c9f4632c138f62b6f130628656e560c5e0fd605ac70e60439dfb5fa5e0005eb1ea6b5dbe1a285d13b602
  | 6, 6 => 0x8cb4ff0c8b5ca02e8b0515ed8afd054c8ade0abb8a3afb788a2afa138828be0a87bd9386875ce98d874059ba8737d2e686ee49ea86a160688620209985d51fd385acc384854c98eb84c85a9584728b8a844c843b83409da783311a8182a271c982703ba8822e7a7d8227ff86821995a281c2b0bc81549f8a8123352e80ddd3b380c0faf580abcf997fa5497f7f9d03447f876ba47f2808637e6883b67e1120277dbee1377d0bd08f7c6ca7c67c684c5c7c67e1437c43110c7c0e738a7b8bc7ce7b780ae27ad3bdc97ac6224a7a61f4577a26226b7a18a9627a031c74798ca74e790be50578ea7e53783b83067824af4278147fc57801015776ee75767697ed4f
  | 6, 7 => 0xa4cb52b5a480a4d6a4325869a3f496a4a3c9c8e6a33bcfcca32eaba6a2e43582a2874938a27fb915a2384aeea171e09da150b5eba14dce60a0a49776a08e387ca08d358c9ff071979fed8f179ef7d74a9e228a419e1510ae9db788b79d3ca2d59d048e5f9c8c6f529bdc757d9bb4ab1b9bac9a199ad8fe889a73f18e99dd9107993f05139936841e98097e21980470159791ed7c971915be96af43d9959158d0958fe8ec950771c094d78f7b94b3aab19483b402946fb41a93de5da893a55ab3939c72a993173b5d931586e792fdbeee924fe6649235988791a7bcdb9175125c9108dd3191056aea8efd13378eb851138e91f7428e419dc98d415db98d16dd73
  | 6, 8 => 0xb83af5fbb7e6c56db7c8edd9b79d9c70b7065085b6ed92e8b6cc30d1b6bd7d98b64551cdb5fd69edb5c0b1dcb5a6b3e9b564f4a2b54b3a73b539d295b48a7366b381053cb2da921cb273769cb214bd4eb207fa7fb2073f77b2054513b1eb62f1b0f079f8b0d202fcb0c3d634b084cadfb07d5c4bb0717212b065cbd7b02b5c02af803354af621250af5b5c79ae4d1aefad8eaf9ead68e3ceaccf4f66aca675c6ac7950ffac63008aac47ebfcac060d35ab5705baab303c00aac2f11ea9f69af8a9e2a8a5a9420186a802226fa7e004aca7b6aa4fa75eb3a0a74f2970a742fea4a71600ada70465daa6338bdea62f18d1a5ed2dd2a5c0d258a5239999a519987a
  | 6, 9 => 0xc9ef4d48c9c822ffc99b1766c9570baec956dd3ac93a6d6dc91c29a5c8c74f6ec8bc31c7c83c42f8c80e0e6cc7b5afcbc791f98ec7822539c7219fccc71c8981c7026426c6cbcbf0c61a76bcc58ac792c57b78acc5734204c5716186c562d5cac501d89bc455e448c44373b9c42e789fc3a32d4bc3897458c306ddf2c2e40980c2df9673c2cb8a6ec1a21ea2c14a7d1ec120e3ccc087ab0ec06b7fc8c004eb12bf94b324bf8e2810bee77103beca0c28bec30c54bdd955cabdb6cc26bdb4a4bcbda0eceebd9ffb5fbd80f729bd629839bd4d6c97bcc463c6bbe5be1abb3ca8e4bb3170febab98381ba561f09ba1b872db9b4ebf6b99bdf84b927369db8e8a3c9
  | 6, 10 => 0xe0eee9c3e04683fddf8ed17fdea36ba8de4330cfdd6f31b0dd1dcda8dcbeda5cdc6f3ec9db8bc212db818314db2bc58adb1c88f3db13ea21db0eb84ada8f36afda778451da3d5e94d9dcb49bd9b9e9a6d96f8400d96e14f8d96d44aad968118bd9076792d8fe5544d898c7efd7e00117d7d1a5a4d78d83c6d78a4004d71220f7d6b836bdd68e697bd6764bbed661fa06d61e0092d572e585d55eb02dd52d37f0d5065664d4f9a333d4dbdabfd489aea5d4515a7bd42904acd33a790ed2f5cf6fd2ccdcd4d281ff4ed2179f21d1c6b230d1b67fd6d1aa4cd7d14cca72d148f762d0aa9e98cf8ed821cf151eefcec848c5ce063bcbccc9d5e8cafd9891ca1ca1d9
  | 6, 11 => 0xefa62eabef9c8fadef532a14eeb1053fee3af611ee0a1515edcf6034ed7c80b3ed7a9ed4ed58c996ec837c8dec4ef7f4ec2e0940ec1085feebf3701bebd942f1ebbed021eb61aee3eb4987d9eae98318ea94b931ea0ac5b5e9df7989e9de03e0e9b3e61fe9a4b474e8df24a4e8d3f12ce8c12fa2e89ea8cae75a7debe6f2b535e6ce6fb9e6cd9da1e6506490e631cd46e60b2032e567d70be548a2c3e53c2242e5307e86e4f7360ee4e530dfe4db7849e4c3ef51e4b56395e46cd8a6e4685a4ae449875ae445cf29e4373401e4063d6fe3eea248e3e0168ce37e4745e36eb5c0e2ed9f4ee22cc3e9e21a3f52e1e46545e1a48a4fe11d824ae11903eee0eef98c
  | 6, 12 => 0xffea9236ffbf9deeff9e3cdbff7b01ebff66e384ff4469b5ff4186c0fedab076fec9255efea975f1fe8d7fd2fe5bdfcffd90d7d0fd85a6d9fcf56042fce1dc83fcd350c7fcc384a7fc900468fc89959ffc7b09e3fc736627fc2f5a6ffbd848e7fbc1cc94fbc0baccfb4080a0faec7f8bfa341297f9ff83f0f9fa532cf9e0299af9a609e6f9386295f8578d44f83ecdb7f83a821df77033caf74a156bf7133fb3f6c3ddf8f6c3666cf6bd93cff652a120f6188f2df5b7e534f52bdc59f474bd4ff4621271f3853533f36e3d73f350ee37f2d3616cf2b559e1f254dcfdf230784ef20304e2f1a25ae9f1499f1ff133bb46f10bc7feeffae162efcacb4eefb42743
  | 7, 0 => 0x5f247df25ef517795eb9536e5c2e13b05915558a58debd5456832b8c551e732d51db39285171b7b94f6731104ea7eb694c6898454c17dab446261df444a256be44686d6243932059431efabb431848924188c1e5411917064043c9fd3fdbc0b63d11f78b39c2a12f3216e1eb317b6a5d2ec78b8f2e2c14012c5545952b9949ce2b7ff88c29014be227bebc3025bdec562515df97242c38c62200a8ef21c6893b205f4d0c1d59fb4718808a7e1773a9691701e541162c9838162a946a10f548e40fdbc44b0fb522fd0f7afd400eeeef0e0cc122b10c74e5bb0b9f98b2090f691808909871078efde60752e6ef07080969042f0bce0414e23c028c45e600f24c71
  | 7, 1 => 0xb7eab974b6ae09a1b4ae3198b42b539ab1734439b1391e7cb063d173af59c7e4af58523baeff2d8eae36bc5dad70886ead5db9eead551b1cac6d0390ab856e8daac2f11eaa213212a9e72701a45b0436a385b72da22f745fa1cb2f68a15a2756a096d74e9ee863539eb86ca49ea754479e13164a9d5a4f729d4bf3ff9b691648925b8bc49244244391863ebb90a071368fe463b18f9570a78f42715a8c461a4b8bf7695e88a813028845d8c98687aeb38508766b82dce69480abcf998033d1dc7f95d5887f162ddf7d5c793d7ac588ce7a04c1c1778f0ba975ff193a7308fdf96d5a530766bb1336656abff264d145716432baff636bbcda62446dd561b03f6d
  | 7, 2 => 0xffae031bfed8b612fe96cb13fda2f615f9f76ba1f987e2b6f96e2178f7af5776f62828bdf414322bf3dbecc8f1e8a254f12017d5f0c4dbcfefc2b2ffef70dae4ef1030ebeefb8f7eeea19148ee994bf8ee3af611ed2257f0ecc10016ec4ef7f4eb523aecea290f74e88e01bae5c07ab4e5514195e4063d6fe214b9b9e201eb39e1c23c68e0ecef5fe05b7550dec5635dd3cfd008d38bc450d36f260fcfb7b15bcd144f15caa0386ac8fec4cac80e0e6cc7c55438c6adaa0ac4821a33c26fae9dc13b0927bc37e22abc20aa84baa62ab4b9f51aadb8ac05ae
  | 8, 0 => 0xf6f5b8b8ea902df2c66c9accb98e8086b762f0afb41bdfa3aacb8ff0a78f0814599be9b2564c93562c35619121a8620b14e17f6b09e2bbbd090d6eb4
  | 9, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc5a5a5a5a555555aaf0f0f00faaaaaaaaffffccccf0f0f0f0aaaaaa55
  | 0, 1 => 0xa0a0a0a0ffffdf000f0f0ff0ffff5f008a8a8a8affffff00a5a5a5a5ffff5a00
  | 0, 2 => 0xf0f0f00ffff00005a005a00ffffa0a0ff00ff00a0a08080fafafafafafafa00
  | 0, 3 => 0xaaaaaa00eeeecece0f0f0f0ffffffff0f0f0f00000003333afaf8f8fffffff0f
  | 0, 4 => 0xfffffa00ffffffa0f0f0c0c00000000fffffcfcf000000ffffa5ffa5ffffffaa
  | 0, 5 => 0x50505050aaaaaaff000000aa05050505aaaa8a8affffceceaaaa888800002222
  | 0, 6 => 0xffffff5555555500ffaacc88ffffdddd555555550a0a5a5affffaaa0f5f5f5f5
  | 0, 7 => 0xffff8a8a00003330aaa0aaa0000000faaaaaaaa8fafafaf0fafac8c800000055
  | 0, 8 => 0xf5f5f5f0aaaaaaa0f5f5d5d5ffffcccfff05ff05f0f0f0a0ffa0cc80f0f0c0cc
  | 0, 9 => 0x55555550a0a0a0ffaaaa8880aaaa88ccdf00df00dadadadaffff0505ffff5555
  | 0, 10 => 0xf0f0d0d0fa00fa00ffffdfdf00003232dfdfdfdffff0ccc05555555f0000005f
  | 0, 11 => 0xa0a0a0f0000000f0555555ff0000fffffff0fff0000f000fdedededeffffdcdc
  | 0, 12 => 0x5f005f0000003030ffffddccffa0ffa0d0d0d0d0ffffff05ffffcdcd000005ff
  | 0, 13 => 0xffffd0d0ffffcfccafafafaf0a0a0a0aff0fff0f050505ffaaaaaaaf00003322
  | 0, 14 => 0xffffccddf0f05050fcfcdcdcfafa0000cdcdcdcd0f0f0ffff5f5a5a500ff00ff
  | 0, 15 => 0xf0f0f0fffafafaaaffff50505f5f5f00f5f5c4c4afaf8c8c5f5f5f5f00002020
  | 1, 0 => 0xfaa0faa0dddddcdcccccccddcccccfcfc0d0c0d0cf8acf8affaaffaa55555577
  | 1, 1 => 0xcfcfcfcfcececece55555544ffff3030ffff00f0ffff00050000fafaf0a0f0a0
  | 1, 2 => 0xcfcfcfccdcdcdcdccccccdcdfffafffaccdfccdf005f005fffff0f0ffffffffa
  | 1, 3 => 0xfa00fafff0ffa000005f5fcfcecfcecfcf8a8affffeeeeefefefefaaaa0a0a
  | 1, 4 => 0xa0a0a00055505550e0e0e0e0fffff0a0cccfcccfffff00aaddddddccf0f0a0a0
  | 1, 5 => 0xfffa0000ffff0055ffff0f0088888a8aff00fa0075757575ffffeeccdddddddd
  | 1, 6 => 0xccddccdd00001111ff55ff55ffaaffa0dddfdddfffff005f0055005523232323
  | 1, 7 => 0xaaaaa0a0cfdfcfdfccceccceccccdfdfccccddddc0c0d0d03131313155555050
  | 1, 8 => 0xcccccccf888a888affffffeeaaaaaabbfffffcfcdddddfdfd8d8d8d80f5f0f5f
  | 1, 9 => 0xf0f5f5faa8aaa8a555f555fffffaaaaffffecec2f2f2f2ffffffffcffff0303
  | 1, 10 => 0xff00fa000f005fcfcfcececacacacaffff0a0affffafaff0f0e0e0fdfdfdfd
  | 1, 11 => 0xfffffc000055005fdddcdddcddd0ddd0ff00ff05ddddd0d0ccccdcdcffff5f5f
  | 1, 12 => 0xffff5500ccdcccdcffff00faffffee00cfcfdfdf0000fa00aaaaa8a8ffff000f
  | 1, 13 => 0xffff2222cccdcccdaaaaaa880000fffafffffccccccccecefffffefea8a8a8a8
  | 1, 14 => 0xfffff0f000005050f050f050ffaaf0a0ff5fff5f0000555500000303ffff1111
  | 1, 15 => 0xffffffcc55555f5f00000f0fffcfffcfff0aff0afffffafaaaafaaafaa0aaa0a
  | 2, 0 => 0x50005ffafffafffddffdd0f0f0a0aff50ff50000005050000003300000a0a
  | 2, 1 => 0xfff0aaa0ff00ff0fff00ff55fffff5f50f0a0f0af0f5f0f500500050f0f0f5f5
  | 2, 2 => 0xfff5fff5f0f0f0c0000a000aaaaaafaf
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1c010598300e063050080c60201834c1801059828040930401c0c60200814c040401980802003
  | 4, 0, 0 => 0xe0804a0341280c3a22413804061a40e02806124130044a0340106c062441180c3a2240b0840e094100043e1a405078061d40e06c061a405004320340c008061740b01c0c1540a04c2212401044200f4
  | 4, 0, 1 => 0x50d002334100083e1d40b04c0e3241884c022940b0100e03405008602f4010045c2d4050081e2c405004062b4050444a0f40b04c0e064050a8020341380406294100043e2940e06c062940500c3a284
  | 4, 0, 2 => 0x5004523d4050cc3a1a40601c061d401004063c4008a46622405008023b405008740f4050e402334010043e384050d00203413808061d40601c661d41b80802364050d4021f40080c24224008cc34224
  | 4, 0, 3 => 0x1a0046622405110020341300802034080044a0340b10c0e0940e008840341310402034010cc3a224050a4661d41300802334138e40203405064061d40090006224050fc020340500c241d405004063e4
  | 4, 0, 4 => 0x1c8040622413808220f41300406124050d0661d40080c982240b004960b40b04c940f40e0284a46405114020341a004062242484c0e094051208e0740500c561d4050a8061d4050044a4640511402334
  | 4, 0, 5 => 0x50e4061d4050441e124130040629406004a60340514802334050088e33405008025142404002074060440e0f401004065040187434224050d0061d405008024f401004064e413004061a4050048c4d4
  | 4, 0, 6 => 0x50045c294051600233413008061d4010441e2240100436464010400233405044520f405004ae334050d4023340b1580e094050441e1a4050088e034050fc061d40515402034018a43a2240500406544
  | 4, 0, 7 => 0x10040660405008065f405094065e40516002034050080246405004525d40e008364640b04ca60640104002034050e84a0340981c125c40b0040e0540516c4a33405094065a405004ae0340b04cb2064
  | 4, 0, 8 => 0x100044a1f40e06c4a0340518402034050043e1240b00416674050046666405194023340508c020340b1900e0942900406224050580e0940b1580e0640b04cc60b40508c0233407004a60343118402034
  | 4, 0, 9 => 0x51ac4a034080040629405148061d4008b85222401004066a40981c0c5c4138044a0341a8040622405008026940500406684050048c1a405044720f40e0284a3340086c3e29408004061a40a04c22254
  | 4, 0, 10 => 0xb01c1270410008025d40b1900e064010e836034050580e064050d4061d42d89406224051bc023340b01c060d40100cbe2241280c445e413008220f4010048c224051b8061d405008da6c4050048c294
  | 4, 0, 11 => 0x508c661d40b04ce6094050940624401058260940e00806724050088c1d40c0284a03411804062240b01cce064050043c034051bc02034050046628401040061d400894662240b04ce20740500452364
  | 4, 0, 12 => 0xb01c0c7040b04c94794051d40203401004841f40087c522240e008363340500406784051dc02034050c0ec0740e094062243100802034080e40203405094661d4051d4023340080ccc224099d00e094
  | 4, 0, 13 => 0x99d00e064060440e79401004067c401058260640507c521d4060040e334130080246413008021f40516c06124051ec0233401040020f410008024640500c3a66413808023340500822794051e8061d4
  | 4, 0, 14 => 0x11fc065e40080c502240b0040e004011f8021f40b04c0e094051f4600740500424334
  | 5, 0, 0 => 0xb04c028501a85826112983d42c014200ce0a0240804062250b04c028301a858c80701875414020880c1ea022d8040622513808220101a9f42c131801d42c130084866a492b0040e0350b04c028201a8290201018a5418010380c1ea020b04c02805
  | 5, 0, 1 => 0x5008022e01a85826110382542c5b4401c66a164401c065a505004060f0928dc14020080d44e160380c3aa1608a1c0e0f50b16c840701a8dc2c01038d942c13318cc3aa340b00406705218040e032e282804131987542c1300a1866a164081c3e1d5
  | 5, 0, 2 => 0xc028040101a80004011988902c130086406a164780c3a22505004060f0d28591c030e9c1414340980466a00050045233401058260146a8282c3a0383d518130080ccca8b0081c062254504c020701a8580e033387542c010387c70a010380ce0895
  | 5, 0, 3 => 0xb0052c3338285826014a80d414024a00406a1600a4c069250508d22030ea8082c640883d4380a0080c34a161c804067050500802032ea98492130080d4400a0100c3aa160998c061d50b0040e031e285826014300d42c130f00c3aa900500802035
  | 5, 0, 4 => 0x99d11e030ea85826030e8a142c1300a6416a1601874e01a50504402030d282804013680d426010186844a0a1a04c02035050040e034c2828048101875414022d80c3aa0a240040e1f531124020701a858269701875414020080c48a64089d00e0f5
  | 5, 0, 5 => 0x58260703202804100080d4380a0080c52a0a01004661d50b0c00e2f382808260101a7542c07078b0e0a260b0040e3350b04d38030ea80802030788942c1300a6c06a0a010040638505268040119a85826010381942c130881cf2a0a0080c520f5
  | 5, 0, 6 => 0x15058260101aa4426070185d42c0314874e0a0a240040e36505044020314a84c02031488940416408047aa1c0b1080e0350002804330ea05826070781942c071987444a1609804da0b50b278020719a870040101889426740081c7aa1600a5806705
  | 5, 0, 7 => 0x504c061d0d2808021b0187d40416098c05ea16098054633509804a6032e28082c13078b14000a1a004668a20081c062250104402031128982c010380d414490081c06a1609805423350b04c020315a85826111283d42c135001c58a160380c3a9f5
  | 5, 0, 8 => 0x2b0040e332e2828040307875414020087c66a16098c1502f505004362501a828040101a9d426740383c58a16098440e065099d00e330ea858263003a9942c1352a3c06a164f0040e0350b04ce60f162858267319875404143200406aa40104c02035
  | 5, 0, 9 => 0x13008260101a80002030d0890000a1a00406802008b8062250b04c029301a87014020187542cab0081c66a1608a800e70509804060b2e285826035507542c1300a8406a340b04c023350e059100701a82952020080d4149100a3c06a160980508335
  | 5, 0, 10 => 0x500822030ea80826030e88942c13470cc3aa113a01c1e70505008020316a858260f0587541413018a43aa0a01004066c5052b8020701a84ce80701875414ad0380c3aa130081c668950b04c02035628082c11079c142c133980c3aa0a011ac061d5
  | 5, 0, 11 => 0x13858220707a858c8012980d42c134100c3aa020b04c023b50500802331b28580e030ea49414160094c06a16098e40233559058020701a85802070fac5468160980406a160980466b050b04ca66301a858ac011280d55e130081c66a0a0100406465
  | 5, 0, 12 => 0xb004a60333a8596801038cd414160081c9ea0a0b004060b50b10c600701a8582601148f542c131987434a0a240055033505004061d0d2858020701939414910081c66a160881c1e67500004062911205826015980d426010380d12a14098044a035
  | 5, 0, 13 => 0xb10c027301a858261901875404162180406a0a0b11c0e3351f858260101a858260309075414025a80466a0a0b0040e515050044a0319a8280401018d941402098441ea1609804063e500028061d0d2058020701941426070183d12a160980406b05
  | 5, 0, 14 => 0x1004061d1128596a01038d9400260100406816098a4661d50500406290eaa6804010188942cb40081c06a020a004067050512002a801a84c02b701971414020080d62a433a0040e03505044720101a828040101ad9492010380ce0a1805008061d5
  | 5, 0, 15 => 0xb04d320b0ea8280401019c9414023680c3aa16098c00eb8513008020307a8282c470380d414025a80406a000500c521d40b04c600717a805503338171492131801c06a0a0380d301d5052440e0307a82802030f86942c130383c58a1c1000802035
  | 5, 1, 0 => 0xb0440e0f4fa858266d0587542c130094c16a1609914023350b04c02be01a9102c130080d49213009cc06a16098057a0350b04c02bc01a85826bb01875404490980406a1609a6c061d50b04c02ba01a858260101ae54c801038ccb8a000100c3a224
  | 5, 1, 1 => 0xb04c062b0ea84c0263199714149a0100c3aa160094c0670501004061f112858021b03919454160980c3aa020080c442d50b040020719a858c8011280d4141600adc06a640081c065c505008220107a82802030f8a5414022d86c06a015400ce05c5
  | 5, 1, 2 => 0xb16c0e03602abc2601038f54145b2900406a16218040e3350081c06672e28593c0701875414020086c66a160998c067950b04c740707a8051e033817142c132280406a0a008940622500028041107a058ac0103afd44c160380c3aa160881c1e225
  | 5, 1, 3 => 0x50580e032fa858c80103919414020080c2ea16320040e1f505058020723285826115403d4260305874b8a16098058233509804c6032e28d02c1319875414230100406a1609844e60f50e0583607232829228f0187542c100081c06a160080c16705
  | 5, 1, 4 => 0xb04c02c101a9242601038cd468160980c3aa16098451e0f50b15802a819a9d0ac01038cd522010380c44a560380c3a5c505058026319a858220707a49414020187c3aa020b158023350b10c020701a82804030e9b142c9e08a800ea160980584035
  | 5, 1, 5 => 0x52440e330ea82804130091942c520980466a2005008021f50981c061d44a88c2c01019c14380a0106c06a0a61808023350b04c600736a8580225199c1404140980466a0209840020350b2ac0e030ea85886070183d4142300a3c06a0a408d402035
  | 5, 1, 6 => 0xb04c02032a28582639018754020701a7cb8ac505008020350500902010fa8082c1300b11492130081c06a162b0055003505008c80101a858261107849414160182c3aaaf0981c061d505058026301a9202601038d942c56009cc06a0a0100406795
  | 5, 1, 7 => 0x505802c701a858ac014780d44c020a00406a160080ce06650b2040e3d0ea92426070183d42c130082cf2a16098c12c2f50b04d2c330ea85826110786942607369b0b8a3f0b04c061d52a858260101a858260101b194141600a5c06a0a1a12002335
  | 5, 1, 8 => 0xb04c22533ca85826012b8cd42c134b00c3aac9050080203501320260101a8580207019a9414342400406a162d81c06725060040e033ca82846130080d42c130094c66a0a0b0040e6950500436030d2859680701875414130089466a161a84c02335
  | 5, 1, 9 => 0x50580e6d3629602c13008cd42c130094c06acc0b04c020b5052440e0336288014011280d414cb0100406a0001040020340b04c020b19a858260119b29440020080c3ea480081c662250b04c06b90ea85826111483d42601478ccb8a13009cc065c5
  | 5, 1, 10 => 0xb04c025701a828b6011280d404010d80c44a160380cbe2250504c020333282804010f83d404163200466a260b0440e0f50b004c6333828040e034917142c870081c06a0005008024640a04c020309285802072308942c560080c34a0a0086c06295
  | 5, 1, 11 => 0xb04c020727a84c028e0197142c130080d94a16098440ecf500028b62501a028040119889428130080c34a16098051ece50b204020766a858c801540cd490010380c44a162b0040e3353201c061d2e282902011280d42c5b0989466a1609894065a5
  | 5, 1, 12 => 0xb04c0e0304aa3c061d381714b0160980406ad20b04c0e6c51005802072ea858741b0380d41448180040ea16098c0c63350b190820101a858b61b038cd42c112b01cf2a160d81c065a50e028040123282804016880d4380a0989406a1609b40c6335
  | 5, 1, 13 => 0xb158020314a858060b0e9c142c1300b5006a0a2401c661d5010c4260101a8082c640080d42c013180ce0a162181c1e2c505058028f19a8282c013980d42c43038cc3aa160991c0e3350b04c020728a829a6010380d414130087c52a020884002035
  | 5, 1, 14 => 0x50580e460ea8502601018a5414013b01c66a1609b40c603500028460101a02846020187542c6400aa006a16408040e5d5321d0020701a858020701b594000a00894668160801c061d50b04c02d501a88c2c13008cd41401018cc34a0a011fc02035
  | 5, 1, 15 => 0x5058028501a82890070187542c430380c3aac301004062250b04c8e0701a85826073c819414d80081c06a160080ce02850500836030ea858b6811280d422560383cb8a0a0100c3a1752da200e032e285826303180d42c010380daea1c0b01c06725
  | 5, 2, 0 => 0x5004ec0701a81c661d38171414234780c3aa0a00894060f50b04c02333329242607078b141401018a466a490981c661d5098440e0f44a84c22073c971522070187444a0a0b0051c03511858260101a858c8014780d42c1300b6406a16558440e0f5
  | 5, 2, 1 => 0x70142501a0280401018f54c4160081c06a1609844720f50b19002030928082c5601875414021800466a1609805b83350e028022501a859b6010380d42c1300b6866a230b00c3a7055784c220707a8001401019990c2160980406a020080c66225
  | 5, 2, 2 => 0x3a0040e333828282c970187542c2501874e0a020a04c061d50504c0203142858c8010186942c01038f562a0a088044a035098044a0311280014010f8a5038160d81c66a490981c061d50b04c02dd19a9d0ac070187542c07369b0e0a160980406685
  | 5, 2, 3 => 0x51f4020719a8282c11039e542c01540cc44a160981c0606509aa0661d2e2829be020080d414021800406a1609805b80350b190020719a82802030d08942c520980c3aa160081c06de50b04c02da01a8280401018b142c012101c3ea0a61808061d5
  | 5, 2, 4 => 0xb1ac0e030ba8082c13369b142c01478cce0a16009cc067050508c26030ea858265319875414020080dc2a0a0100c661d50b04c02dd01a89c2c01038cd42c640881cf2a020b004069f505380020701a958020701a2542c564780c3aa163584c4a035
  | 5, 2, 5 => 0x37858260119a8982c010387d42c11039e4cea160981c122c50b00510070fa84d1e330e97142c100081c1ea161c958020350980546032e2858c801018a542c13038bcd8a160981c065f51005802072328580207338cd4e8010380d3ea16098040e465
  | 5, 2, 6 => 0x504c4a030ea829221b0380d42c350980c3aa010380d12e250b04c16330ea859020103919414910380c2ea133a005503351305802072328801402008cd4147d0081c06a0a0080c522250b00550031128286801018cd4047f0080c44a135400c3a5c5
  | 5, 2, 7 => 0xb0051c0338288004130087d438020986c06a0a010e80203505009020119a8582663078cd42c13479b4d8a0a0116c023350500802032d28580207019f1492430081c06a640881c1e5c50b04ca6030eab302c13058754141600a8466a0a0100484035
  | 5, 2, 8 => 0x44a0311204d1c030e9714267400aa006a1609a3d9c1d50b04c021e01a9bc2c130080d42c1300b8c06a133a004e60350b04c0233142858ac07078b142c13471b4d8a162b01c661d50b0051e03112858fc010387d42c01199c034a0a0b2a0661d5
  | 5, 2, 9 => 0x13028040101a8282c015180d4140200a2006a16098052e0350b04c0e79162829a6070187542c110801c1ea020b004069250b004061238282846910080d5ca160081c06a0a72008020350505802a101a858fe0701979414020080cbca000500406284
  | 5, 2, 10 => 0x53a4040101a88c2c1319875426014b0ccb8a0a11804061d50505950030ea89804640080d42c1300aa1d0a0a738040e3350b04c02e601a85826d40187541448088040ea020b190061d5050591e330ea85826630183d430160380c2ea163200526035
  | 5, 2, 11 => 0xb04c029c01a84c020701bb142c430881c1ea160081c669f505008b60307a800142301875014eb0100406a1609805d4035408040e3d2e28580229199c142c1300b1c06a0a0100c3a225099d0028f01a9d0ac010383d42c136a80c3aa162b01c061d5
  | 5, 2, 12 => 0xb005760338284c0296019714041609bb43aa0a01004662f50b1911e030ea84c60071797142607078b0b8a1609894661d50b0440e7938282802250187541413008cc34a0a011f8020350b04cea0119a82916010380d42c130081cd2a160d81c06245
  | 5, 2, 13 => 0x70041b01a0701402008cd414340100466a020b044ac0f501050261100a8082c5b4400d42c1300bb806a160081c069f50e008021b01a8582601019e14ee160980406a0a010041e3350b04c607603a8282c8e0187542c112b2800ea0005094061d4
  | 5, 2, 14 => 0x881c1e702e280828130883d41413008a466a133a0040e3350b01c060f4fa8282c014b0cd4143400aa066a027804c020351002802030d292426110383d42c13009cc66aef0980406285089d0ac0707a80040020087d02c133a80406a160981cda6c5
  | 5, 2, 15 => 0xb0040e334928004e020080d02c130080d54a0a40804061a50b04c061d33284c2274039e54145b0080c34a0a00894061f501058661d3828280411008cd40413008cc44a165a0040e46505008020317a8082c13089e542c133d00c3aa1609adc061d5
  | 5, 3, 0 => 0xb16c26030928282c014b00d4143400aa006a163201c1e2c50b04cf60119a858c8071987542c13009cc06a0a011ac020350b2ac02075fa85802532580d42c130081c12a0a0b0c00e2f50b0040e2e16a8282c07078b1414340100406a16540cc3a705
  | 5, 3, 1 => 0x2802330d20582607230754040101888bca16478cc3a705100580e1f0ea85826070483d414a20081c06a2001004062251b828040119a828040101bc54380a0100c1ea16098051c33500058260704a0801401018a542c130083c16a340b00466705
  | 5, 3, 2 => 0x165400c3a7050b0040e034929d00e030e9c14145b0080c52a160399c661d5
  | 6, 0, 0 => 0xb16d0201038cd82c014780c3a7060b1900e030787582c1300a3c060f60b20402070196982c5b0981c1e3360b04c0e030796982c1300aec06f2601058260101bc5814160380c1e1d600058c80701875414160081c3e3360b0040e0307a49814160081c06a761a05826015400d82c9e00a800e036
  | 6, 0, 1 => 0x140101869000164780c3a7050526804130080d814480081c063360b0040e2e0188982c8109804062960e0282c070187582c5b09804062960b04c22015400d82cf4098040e0360b3cc26010380d8001609804661a50b04c22a00380d80016098051c0350b04c02070197982c1308804e6036
  | 6, 0, 2 => 0xb04c0203078498000a0104c061d505058020701919814160881c061d60b04c0e030e88982c9e098040e03609844e8070183d814160081c062d6050580207019b182c6b098051e0360500826010187596a130081c665c60105826110183d840162d8040e03605058d6070187584c16098040e036
  | 6, 0, 3 => 0x5a84c02070197182c130080c1e1a6000582601148cd42c133f0040e0360005822560383d42c130081c06f6600058b6880380d42c1300a8c065a60b04c02f5038cd814160081c663660b0040e6d019c182c1300adc06b160b04c22014780d82c112b0040e0f6098040e035897182c5b00a200e036
  | 6, 0, 4 => 0x500826010187d82c1308a200e0360105928130080d846910b04c061d6000582611039e542c130081c06f86000000401018891ee16098440e0f60081c06333817182c01038cc3a7060b04c0207078cd82c130081c66b86000001401018a5026073680c3a5c60b04c2201039e582c5b4081c060f6
  | 6, 0, 5 => 0xb19026110383d922160081c067060b04c0e330e8b1928133a0040e0360105902130187582c5b09805460360b04c0e0f198bd82c1300bd40e036050580207018d983816098040e3360005826015d80d404162d84c061d60b04c02077c80d81416098440e0f60b04c2207079e580016038cc3a705
  | 6, 0, 6 => 0xb04c2201038cd828160081c067064d0082c13008cd814160081c06b160984402070797182c130081c06b860b04c0e031e87582c130080c520f60c0282c070187582c130094c067960b04c60071987582c1308804061a60105826013680d82c6b098040e336050596a01038cd82c130081c06986
  | 6, 0, 7 => 0x9805500319971800020b04c661d50b16c268f0187582c1300aa0661d60b04c0e030e8b18000a01004061d50e0802c010380d82c010380c3a2260b04c0e03078bd800260b0040e0350004c2207079714000a4d008020350105826011987582c13039b43a6c60b1ac02070196982c1300a651e036
  | 6, 0, 8 => 0x7b858ac010380d82c1308804062960005826a81987559816098440e0f60000014020187502c1300a3cda036000580e030e889400164f0040e0350b04c600701875814160081c06726050580e6d0187582c130881c1e3360b204268f0187584c160081c060f60b01c060f0e9c1814165a8040e036
  | 6, 0, 9 => 0xd02c13008cd41491098040e0360b1ac26070183d82c5b358040e0360b0040e03383f589216098040e03657a0426010380d82c130081c06cf60e05902010380d82cfc098051e0361b8582601038cd82cfb098040e0360e05826070183d95e5b098040e0367d05826110383d9ee91098040e036
  | 6, 0, 10 => 0x10582603078758260701874d85c60b16d0201038f581416088040e0f600058268f198754001609805460350b0440e030e9c19a4160981c061d605058b61b0380d82c1300aa0061d6099d002070187582cb4098040e0360b04d40070187582c010380cd87060b04c028f1987582c9409a200e036
  | 6, 0, 11 => 0x58c8110383d42c130081c5c0360005826014200d42c94098040e336001580207019714000a0b0440e0f57b8582607019e586e16098040e0360002804010187d42c010380c3e2260b19022010383d82c130081c06cd64885826014780d82c010380c442d60005826a801875400133a01c061d5
  | 6, 0, 12 => 0x4c020701a2542c1300a38061d666058ac010380d82c430081c062c6010582601019b195c16098040e0360b04c0207368cd82c130081c06fe60b1580207018cd814160086c0e3360b204260719875804163584c061d60505802a8018cd82c5b0981c661d6000d02c130080d490160081c66706
  | 6, 0, 13 => 0xb04d10070187582c130081c062467f8082c1301875890160081c067060b04c0e030ebc9826113a01c061d63204c0207019718001609a38061d5098040e033c97182c134780c1e1d60b04c020701975840160981c061d6010582611018759f4162b0040e0364805826010380d83016098040e036
  | 6, 0, 14 => 0x2922010380d40016408040e3d50b04c0296198bd8901609805503360b04c02030e86982cab088040e0360b04c028f019b180016098052c3350b25026070183d814160380c3e1d6488582601038cd82c130081cda036050580e030e9b182c6b09a3c061d608958020701971814160081c06176
  | 6, 0, 15 => 0xb04c0225018cd800165a0040e0350b04c0207078b182816098040e3360b04c20010380d82c073680c3a7060b04c0e6d0183d800160980c3a1a52484c0207018b182c1300a38066c60b0040e035f9c1826110081c06896051202601038cd82c1308a3c061d60b16d02070187582c130081c06386
  | 6, 1, 0 => 0x7b858c8010380d82c13088040e3d6000582630038bd41416098040e466000582607078b14400a0b0040e1f601058260101c0595e13088040e0360e0282c1b0380d804160980406ed60b04c60010383d804165a84c023360b04c020701c0182c130081cf26c60b04c6001038bd9ee16098040e466
  | 6, 1, 1 => 0x618082c01019c182c640081c067960b10c26010380d82c130380df01d60b04c0296018bd890160980550036050580207019e58140209804360360b04c0e0f19875804160980406b160005826014b00d42c5b0981c066c60b04c22390080d804160980406b660b2d42601540cd82c13038cc5e1d6
  | 6, 1, 2 => 0x661202601038cd80416099b4061d6010596a130080d82c6b0981c661d60005826031487542c110081c1e7060b04c0e034c07582c130081c66fd6488580e030e9c1922160981c060f60b04c020701c099ee163201c060f60505902010387d82c130080c521d60512026010380d81416320040e036
  | 6, 1, 3 => 0xb04c020701b0182c130881c1e2c60b04d328f0187584c140b0040e0360b04c22071987582c130380c1e1d6660582601039b182d03098040e3360b04c02070f8cd82cb50980550036000582207079c142c130380c5e1d60b0040e033c99d804160080c667060b04c020701a9d82c130081c666c6
  | 6, 1, 4 => 0x530c04130080d82c130081c062d60105826110083d82c13479b4061d60005826115001d528af098040e0366612026010380d82c130081c0704666058c8010380d82c1308805400760b1900207018cd838160981c061d6320040e030797199816098440e1d60b0055003199c1800640081c065c5
  | 6, 1, 5 => 0x524426070187582c5b3581c061d60005820010380d42c130380c1efd6000082c130883d426113a0040e0f60b04c02070191982c130881c061d60b3f0268f0187582cfb0981c061d61005802070187d934020b04c061d6000289001038cd42d03098040e0360b2502601038f59ee910981c061d6
  | 6, 1, 6 => 0xb1580207018b19221609a3c061d60005886010380d4000a01004360350b004360701889814160081c3e0f60b16ca4130080d82c130098c06336050082601018cd82c810081c061f6000282c010391942c1300a3c060b60004c22740383d42c130081c663660b01c061d361c19ee160081c66706
  | 6, 1, 7 => 0xb04c0e6d1987582c010380cf2706000040e333817142c11080040e0360b04c02075f8cd82c130881c066c60b04c0207018d98380a0b0040e4660b4142601540cd82c13088040ef260b04c0207368b1846020b04c020360505802071988982c6b0981c066c60002890010380d5ee16098c00e336
  | 6, 1, 8 => 0x50582601540cd998160081c66706098040e031e97182c81098440e0f60b04c028401bf5800020b158020357b85826300380d82c5b098440e0f6098c00207199719ee160380c1e7067b8582601540cd9f416098040ebf60c058260701875814163f8040e0361885826010380d804160980c3a6c6
  | 6, 1, 9 => 0x2986020080d42c13039b4061d6000580225019c142c5b0081c06b160000828130080d414160d81c061d6050580e030e85d986020b04c023360012426010380d400742b0040e0350b2056a01038cd82d0509805500361185826014780d82c43088040e0360b25026070187582c811a84c02036
  | 6, 1, 10 => 0x505826015400d82c134700c3a6c60004c02a8199714000a4881c061d501058c8130080d826300081c065c60b41826010380d8041609804067967b85826015400d82c134780c3a6c60081c060f381718041409804060f648858260719875826010380c585c60524402070187582c130081c06726
  | 6, 1, 11 => 0x88040e033817181416180040e3367b85826014780d82c13088040e2f62484c22010380d998160980550336089d0ac010380d814020980406226000280401018cd42c010380c662261a1202c13008cd8041608958020360981c06330e97182c815a8040e0367d0580207019c198a020b04c02036
  | 6, 1, 12 => 0x98040e032d17182c130086c0e336648082c130080d8001609804a60350b04c020701c1d826740081c063360b04c02a8318cd868480b04c020360a0582607018758000a098044a0350004c02a80197142c640081c063d60b04c0e6d019b181416098051e0360b190020701a49814160081c063d6
  | 6, 1, 13 => 0x50580e0319875996020b04c020360b16c2607019e5800162b0040e3350004c028f019714000a0b005503356605826070e9b181416180040e0360b04c02530183d9f41609a800e0367b85826880380d902130081c665c60b04c0e330e9b19981609805500362d84c020719971814160081c062c6
  | 6, 1, 14 => 0xb20426015b80d82c130380c3e1d6000082c640080d42c81098044a0360b16c26011280d826014401c065c60b04e14010380d82c130380c3b0466605826014780d82c130081c061760b04c02a83180d82c130081c070960b04e10010380d82c1300a3c063360005826010182d522160981c066c6
  | 6, 1, 15 => 0xb15802070183d8b6810081c065c62405826300081d8b6130380c1e5c6000280401018895ee160981c1e3360505802420380d82c5b0086c0e0360105826016880d8041632004060f60b1902601038cd800162d84c4a035100282c01038cd8000a0b005500350b1fc02070188982c130081cf2336
  | 6, 2, 0 => 0x282c014780d42c130080c661a61005826010387d890160981c661d6860582601038cd82c130081c070b66605822560081d838160986c0e0360505874010380d81416408040e33600058b61b0380d414162d8040e336050580207019699a616098040e0360b044ac01038cd82c134780c161d6
  | 6, 2, 1 => 0xb0c00207199c182d0d098040e0360b04c0e033c8bd82c5b098040e4667b8580e030e9c182c13009d80e3360505802070197980000050044a034098040e0f1997182cb40081c06bf60008c2c130080d400020b04c02ed5118082c130187582601038cc5e5c60b04c0207019e580016098044a335
  | 6, 2, 2 => 0xb43c26010380d82c81320040e03613058c8010380d890160981c061d60b25026110383d82c6400a200e0360b16cc8010380da1816098040e0362404c020701bc984c0a0b0040e0360b04c2201039b582cb50981c661d60b43826010380d9f416098040e3360505802880380d9b016098040e036
  | 6, 2, 3 => 0x82c01199c142c5b3201c060f60b0040e03161c182c13009d80e036098440207199718461609a3c061d60081c061d3817182c1300894060f605058b6070183d9981609805760360005826015b80d42c130080c52336098040e0317971814160380c3a2260b044ac070183d82c130380c3ab16
  | 6, 2, 4 => 0x7f8082c1300bb58041609804063d6050580207198bd82c07018cc3a7060b04da001540cd8d6130081c065c6010582630008cd8001600aa0667050b04c2207019e582cb50981c061d605058fc010380d8000701874e05c50b0c00207019c182c130380d7e1d6000582601019994400a0104c02036
  | 6, 2, 5 => 0xe0282c01038cd986020b04c061d60b0054007019c182c13088044a0360a05826110081d9f4160981c060f60b1900207078cd9ee1609805080360e058021b0380d998160380c3a7060b04c6001540cd814160081c1e3360b04c6007018b180016320040e3350b41826070187582c130081e20036
  | 6, 2, 6 => 0xa05826110383d82c130881c1e1d60105826300080d9ee1609a3c061d60b04c02070f83d82c13009cc062c60005802a8019c1400740081c06705010580203079c180016098040e4650b04c0207079b18041609804062c6000802c010387d598164f0040e0367b85956010380d8001c0b06c0e035
  | 6, 2, 7 => 0x1058260101b85804160980c661d6000280413008cd41416088040e3360005902010387d42c130081c662260b04c60015400d8141609a3c061d67005826010380d82c130081c0711600058c8010380d414160081c062f63e8582601038cd82c136800550036099d00207018b1826110380c1e5c6
  | 6, 2, 8 => 0xb0040e03383c9822740081c067060004d1e030e9714fa16098040e0360b0040e030799d82c130080c161d60b16c2630038cd8681609804063360b04cfe010380d80416088040670605058d6010380d826014780c3a5c600058028f019c142c135400c661d60e0582601039198001609804c6335
  | 6, 2, 9 => 0x1058b613008cd928130081c065c6010582601019698140209804060f67d05956010380d82c010380c445e60b04d1e031987582c64088040e0366605956010380d800160980c161d57b85968010380d8002005008020350005826013180d440160081c062261b8282c01038cd8380a0b01c060f6
  | 6, 2, 10 => 0xe02804130080d8000a01204020350b20402070188982c5b09805503360b158020701875902130380c3a5c60505822070183d8000a0116c020350b16c02070188984e16088040e0362d84c0e030e9719ee160981c661d60b04c360701875804164084c0233666058268f0187582c130380c3a176
  | 6, 2, 11 => 0x105826014400d9a6160981c061d60505802071700d846910b04c020360105826018900d86e0a0b0040e036000582601018a1400162b01c061d50005802033806942c130081c7a3360b16c26300380d82601039b4065c60505826071987582c13039e4661d60b19022070183d82c810980550336
  | 6, 2, 12 => 0xb04c020701a4999816098040e2c6748082c130080d82c13180040e3360b16c26015400d8b6133a0040e0361185826010187582c5b09a800e0360b0040e0f199c18901609844020760b04c0207198b182c130380c3b0b60b0040e33179c182601038cc3a5c605058028f01875814020984402036
  | 6, 2, 13 => 0x1058b6130183d800230b04c061d50505802070197599816098c002076100282c070187582d13098040e3360b04c0e033c8758000005008023344884c020701bf59200a0b0040e0360c0282c010380d800160081c662250b20426015400d902133a0040e0360004c0e330e9714000a0b23c061d5
  | 6, 2, 14 => 0x505902070187582c1300894061d60b04c220736875814162d81c061d60505802070189182c1300a58063366605826071987582c112b01c061d60b04c220103afd800160081c069f50505928010380d800160080c527050b04c0207369b182c131801c662f601058b6810080d82c640981c061d6
  | 6, 2, 15 => 0x660582201039c182d13098040e036010582601078cd8001609894061d50b04c60010380d8041609804662f600028260101869414160081cda0360b0440207199c182c81098051e0360b16c26014780d82c130081c062c60b2040207018f5800160981cda6c50b04c02a0038cd82c010380c5e706
  | 6, 3, 0 => 0xb04c02071996981416080040e03605058020719875868020b04c023360b04c6007018bd82c130081c069d60b04c02a8078cd82c130380c1e2c60002804010183d42c010380c1e226050580207018e1826070183c3a5c60b04c02a8198bd9ee160981c066c60b04c020719a99800133a0040e335
  | 6, 3, 1 => 0x105802030e9c1826010380cd85c6000582601478cd4041609804062f60005826013980d5a416098040e0363584c0e030e971934020b004067060b044020701a7d82cb50081c06b16000282c07198754681609805503360007014020080d438160081c062267d05826070187582c13088c00e336
  | 6, 3, 2 => 0x9844e801038cd82c5b40a200e0360002804110080d42c1300aa0060f6099d002070183d8000209804062250b04402070188982c13009080e0360b204260101869826110380c3a5c60b04c02a8018bd82c5b09804061a6000282601018a542c130081c06a66100582601038cd804160984402336
  | 6, 3, 3 => 0x58020701a4942c131d0040e03601058d6130080d82816320040e0365205826010380d82c640081c061d60b00436070187d82c1300a200e3360b04c0e0f0e9b182c13088c00e0366605826115001d9fe020b04c023360b0440e03079c1868020b04c02036000082c030e9c142c130880550336
  | 7, 0, 0 => 0x2405826010380c66e1c0b16c26010380dc00162da04020701b0002c5b0981c060f6000282c010380c3ec164084c02070183dc2c5b098040e0307b8002c1300a200e036003fc04160980406cf70b04c020701afdc0016098040e0379300026113a0040e036000802c130081c06c000105826110080d800000b04c028f01a800000a0b01c061d5
  | 7, 0, 1 => 0xb250b6130081c06e0a0b04c021b0380dc00163584c020701b0003816098040e036000002c0701874e0a006605826110081d8001609844020719b0002c010380c3a7060005826010380c5ec00000582601018a542cb5098040e0319b8002c130081c1e3360b20426110081c06e162d84c22010380dc0016098040e3317b000001609804061a5
  | 7, 0, 2 => 0x5902130380c3ac000b16c2607018759f4f70b04c020701b8282c130081c063370005928130081c06c164084c020701875c2c5b098040e030ebbdc2c130081c06337000002c134780c3aa000b04c028f0187580016098440e0307b00000020b04c061d50b04c22010380c1ee000105826010187582c944084c020701b80134020b04c02036
  | 7, 0, 3 => 0x505826010380c44e163584c020701875c000a0b0040e0319b0002c130380c1e1d60a05826010380c1ee16098040e0307875c00140b04c020701b3e99816098040e0376605826010380c66e004885826010380d800000b04c0e330ea8592813088040e0370004c0207018ccb8c000b04c02071987580016098040e6d01b00014160086c0e036
  | 7, 0, 4 => 0x207019c0b8a000b04c020701afd82c130081cda030eb80014160081c062260005826010380d62c002405826010380d800165a84c020719b001ee160081c06706001202c130081c66c000b04c22070187580016098040e030fb05902130081c06b170005826010380cd8c1609844020701875c00163584c0e030eb0002c130081c06fd6
  | 7, 0, 5 => 0x7b85902130081c06e000b04c02a8018cd9ee162d84c020701bb302c1300a800e037100282c130081c06e000005826110383d400020b04c020319b0002c13088040e0f6002442c130380c3ac910b04c020701875c00c301058260101b05826300081c06337003302c010380ce0c000b0040e03199c1800160981cda030eb0002cb5098040e036
  | 7, 0, 6 => 0x5826010380cf2cf70b04c02070183dc0000098040e332e2b302c81098040e03766058b6130081c06e164084c0207018cdd9816098040e03793858b6130081c06337000282c130081c66c004084c020701971800160981c061d3630819816098040e0370016c26010380cb8c007b8582601038cd8001609804360701b05826010380c3a6c7
  | 7, 0, 7 => 0x505826110081c06e00098040e03079719ee1609844020701b8000016098044a0350e0282c130081c06e000505902010380d8000a0b16c020701b0019816098040e3360005822560081c06c163204c02070183dc38f70b04c020701b801ee160981c060f60505826010380c1ee16098040e03079e5c00163204c020701b000400a0b0040e036
  | 7, 0, 8 => 0x5826010380c44c162d84c0207018f5c001c05058020701b0002c640081c060f6000282c010380c1ec0000058c8010380d5f41609844020701bb302c13088040e0370b04c22010380c66e00000082c01019c140013088040e032e3000000a0b0040e3356605826010380c1ee007d05826010380d82c130081c060f19b85826010380c662f7
  | 7, 0, 9 => 0x4160980466a000b04c0207018b1800130081c061d2e33dc2c130081c06fd70b16c26010380cb4e000b04c0207018f58000a0b04c0e030eb0002c13180040e336003dc2c130380c3ac0a0b04c020701875c00020b204260101b00004162d84c02036000002c01038cce0af70b04c020701875c000005008260101a8001416088040e036
  | 7, 0, 10 => 0xb04c22010380c58e000b0440207019c18001609805400701b00198160981c061d60b20426014401c06e000b04c0e031987581416098040e030fbb302c130081c061d7000002c1300aa066a000000014020080d000000b0040e031128802c81098040e03700000260701874b8a16098040e0319875c0016098c0020701b0002c010380c1e706
  | 7, 0, 11 => 0x164084c020719b0002c5b098040e3360005826010380cb4c0005058020701875800000b04c02a801a800041609804060f6
  | 8, 0, 0 => 0x20b04c02035000580207019c14000a0b0040e0356605826010380d82c130081c063360004c02070197141416098040e0367b85826010380d800160981c061d50b04c02070187582c13088040e0360b04c02070183d80016098040e3350b20426010380d82c5b098040e036
  | 9, 0, 0 => 0x16098040e035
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
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcc1b870ff1f9fd000060200e0000fffc66eff1b87800e3f93ffff9fd
  | 0, 1 => 0xe0602ff1c06cff1ffffff1c06cff1c06cfffc06c00e0602ff1c06c
  | 0, 2 => 0xff1c06cff00048f01c024ffe064af0fc0240000000ffffffffffc06c
  | 0, 3 => 0xfffc06cff1f87cff1c06cfffffff00e000000e4787ff1c06cfffc06c
  | 0, 4 => 0xfffc06cfffc66e00038100000000ff1f87c0003f93f0fc626fffc66e
  | 0, 5 => 0x3991fffffff00006020000000ff1c06cff1f87cff1806800e4606
  | 0, 6 => 0xffff9fd0000000ff18068ff1b9f90003991ff1f9fdfffc66e00e3f93
  | 0, 7 => 0xff1c06c00e4787f0fc6260003f93fffc66efffffffff1b8780003991
  | 0, 8 => 0xe3f93fffc66e0003991ff1b878f0fc02400e0602f0180200003810
  | 0, 9 => 0x399100e3f93ff18068ff1b878f01c024ff1f9fdff00048ff039d9
  | 0, 10 => 0x3991f0fc024ff1f9fd00e4787ff1f9fdf01b83000039910003991
  | 0, 11 => 0xe3f930003f930003f9300fffb7f0fffb70f00048ff1f9fdff1b9f9
  | 0, 12 => 0xf01c02400e0783ff1b878f0fc6260003991fffc06cff1b8780003f93
  | 0, 13 => 0xff039d9ff1f87cfffc66eff1c06cfffc06c0003f93fffc66e00e4606
  | 0, 14 => 0xff1b9f90003991cc1b9f1ff00048cc1b870ff1ffff00e06020f03fdb
  | 0, 15 => 0xe3f93fffc66eff039d9ff1c06c0003810ff18068ff1f9fd00e0602
  | 1, 0 => 0xf0fc626cc1b9f1cc1b9f1cc1f8740003991ff1c06cfffc66e0003f93
  | 1, 1 => 0xff1f87cff1f87c0003810ffe07cbff03fdbff0004800fffb700e0602
  | 1, 2 => 0xff1f87ccc1b9f1cc1b870fffffffcf1b9f90f039d9ff1c06cfffffff
  | 1, 3 => 0xf03fdbf0fc626001f9b5ff1f87cff1c06cffffe7effffe7eff1c06c
  | 1, 4 => 0xe0000000399100e3e12ffe064acf1b878ff0064acc1b87000e0602
  | 1, 5 => 0xff00048ff039d9ff1c06ccc1c064f0fc02400e3f93ffff87ccc1b9f1
  | 1, 6 => 0xcc1b9f10000181f0ff9b5fffc66ecf1b9f9ff039d9000399133e460e
  | 1, 7 => 0xffe064aff1f9fdcf1b878cc1f9f5cc1b9f1000399100e07830003991
  | 1, 8 => 0xcc1b870cf18068ffffe7efffc7effffbffbcc1f9f5cc1b9f1ff1f9fd
  | 1, 9 => 0xff1f9fdfffc06c0f039d9fffc66efffbe7afffc66efffffffff0404c
  | 1, 10 => 0xf03fdb0f039d9ff1f87cff1f87cff1c06cfffc66e00e3e12ccfbff3
  | 1, 11 => 0xfff80680003991cc1b9f1c01b9b1f0fc024cc039d1cc1b9f1ff1f9fd
  | 1, 12 => 0xff00048cc1b9f1ff03fdbfffc06cff1f9fd00fc024fff866aff00048
  | 1, 13 => 0xffe464ecc1b870fffc06c00fffb7fffb878cc1f874fffffffccf8662
  | 1, 14 => 0xffe3fdb000399100e3991ffe064affff9fd00039910004004ff001c9
  | 1, 15 => 0xffff87c001f9b5001c024ffff87cfffc06cffffffffffc66efffc06c
  | 2, 0 => 0xfffc66efcff9f5ff1c06cf0ff9b500000000000783001c024
  | 2, 1 => 0xf0fc626f0fc024f0ff9b5ffe3fdbff1c06c00e3f93000399100e3f93
  | 2, 2 => 0xf0fffb700e38100f00048fffc66e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcc5ba7000231ee552fbeeaaf35ffaad0e6effdbf70aaf3f80aad0411
  | 0, 1 => 0xaad0e00ffff580550ca00ffaf5808850a6effff580ffdce11ffa3580
  | 0, 2 => 0x550c000ff825000021080ffd2f00f0fd080aad0e00aaf3feeaaf3580
  | 0, 3 => 0xaad0400eedbe7e550c07ffffff80aaf3580002408fffdce7fffff5ff
  | 0, 4 => 0xfff3580fffff80aad3f00000007fffdff7f0000a7ffffde91fffffee
  | 0, 5 => 0x23180aad0e7f0000a6e550c011aad0e6effdbf7eaad0e60000000e
  | 0, 6 => 0xffff591552f180fad9e60ffffff1552f19100210eeffd2f00fffff91
  | 0, 7 => 0xffd2f6e0024080aad0e000000a6eaad0e60aaf3f80aad3f600000011
  | 0, 8 => 0xfffff80aad0e00fffff91ffdbf7ff5fd091aaf3f80fad9e00aad3f70
  | 0, 9 => 0x552f180aad0e7faad0e00aad0e70d07d0808873beeff8e511ffaf591
  | 0, 10 => 0xaaf3f80a0f1080fffffff002008edd7fbfffadbf00552f1ff000007f
  | 0, 11 => 0xaad0e000000a00552fbff007dafffafff80050007fcc7bbfefffbff0
  | 0, 12 => 0x502d0800020080ffffff0fafde808873b80ffff591ffdff71000ca7f
  | 0, 13 => 0xfff3f80ffdff70ffdce7f000006ef5fd0ff550ca7faad0e7f002408e
  | 0, 14 => 0xffdbf71aaa3580eefbff0aa82500dd5fa71550ca7fffdef110f02f7f
  | 0, 15 => 0xaaf3fffaaf3feeffa3580552f180ffdbf10ffd8e70552f1ff0000000
  | 1, 0 => 0xaaf1e80dd7bbf0cc5ba71cc5fa7f8853b00d85da6efafdeee552f19f
  | 1, 1 => 0xdd5fa7fcc5ba7e552f190ffa2580ff82f00ff825110071aeeaaf1e80
  | 1, 2 => 0xdd5fa70cc7bbf0cc5fa71fafffeecd5bb7f050217fff8e57ffffffee
  | 1, 3 => 0xa02f6efafff80002d0ffdc5fa7edd52a6effdbf7effdfe7faa8046e
  | 1, 4 => 0xaad0400502f180aad3e00fff3f80cd5ba7fff82f6edd7fbf0aad2f00
  | 1, 5 => 0xfa82500ff82511ff8e5008850a6ef0f108077af591ffdbf70dd7fbf1
  | 1, 6 => 0xcd5bb710024081f5ff191fafde80dd7fbffff8257f0502111338440f
  | 1, 7 => 0xaad0e00dd5fb7fcc5ba7ecc7faffcc7faf18873a8033a45815523180
  | 1, 8 => 0xcc5ba7f8850a6effffffeaad0e6ffffbff0dd7fbff8873be0550e17f
  | 1, 9 => 0x552d0ffa8d0a6e552f1ffffd2f6effdbf70778c47fffffff0ff8650f
  | 1, 10 => 0xf02f6e050007fdd5ba7e8853a6eff8256effdef7faad3f00ffffff1
  | 1, 11 => 0xfffb580050217fdc7fbf0d87fb80f0fd091dd73b80cc7baf0ffaf5ff
  | 1, 12 => 0xffaf580cc5bb70ff82f6effdb500dd7faff0071080aad0e60ff8257f
  | 1, 13 => 0xff8250ecd5ba71aad0e60007daeefffbff0cc5ba7efffbffeaad0e60
  | 1, 14 => 0xfff3f800021080a0f3180faf1e80f5ff1ff002d091000400fffa6581
  | 1, 15 => 0xffffff0552f1ff000c07ffdffafff0fd0eefff3feeafd0e7fa0d006e
  | 2, 0 => 0x500011fffdefffdffbf1550006ef0ff180000c011000000f000006e
  | 2, 1 => 0xfad2f00f0fd0fff0fd091fffff91500c06eaff3f910002100aafff91
  | 2, 2 => 0xfffff91aaf3f80000006eaadce7f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 276 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 276 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 276 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 276 then wireAt i else 0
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
  | 4 => 110
  | 5 => 1206
  | 6 => 1772
  | 7 => 412
  | 8 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa86d34cda4812f61a2160cd399ed02c993f22c279250b88790d0eb9a90c05541904dd8cc8e421c2a8d96fabd8cdd1c2088ee3fb1862baf9c840d638882b92db582919fd1803f581a8015c1697ee4414f7c4eb62879e39a507681c60c76643bf86ee9a0886eced4af6d0225c969e98252646b0e305cecb9295a63cdbe4c159a5141e4fd5f40d5fe5e3e402daf3c91981e3adec7313a29d7083711339134e626773449230a34337edf321532cb31a9d1b1319214de2bed88ef2a146a6829f68c8929d1677f218fb00d1fde1e8c182178df181471031725c19315d51d731420eb5112f36c160fbb60250ba064d109706b10075880380452fe4c03a2f6fe018dd89e
  | 4, 1 => 0xfe982b5ffdc595e5fb41e63ff9ba9321f883cab9f100c8d4f0984b14eca76d63ebe84998ebc011bceafa55c8e99e3be5e72c276be53c2242e4d660b2e27ceeeae2514bcedf48bfcddf06e106d598efd4d543a04ed40b0728d263769cd09ad364ce85a7ffcd4d403dcbcc7fcbcae619e3cae571f0c8c7cdcfc373f156c2fdedfec16f70aebc86b0f1b903fe5db6e5b249b69d806bb36ceb95b2a7a053b1cf63c8b1a258c9b191d5d0b14383f9ae72755caca675c6ac5dc2ed
  | 5, 0 => 0xf1e50f80ecb54110df3a9c50d8d13cc0d7774cd0c6bbb550c4e12350c04bd4e0bd7dc200ba250530b6d6fe20b6b9a180b50fd620b351f790b2d33aa0a45f4e808e7f7c308beeedb08ab740d088bed70087f84ce087ecf2c08731b7308562ef5084b891b07dc3e8807d0325507c6f97c07885c5b075f8c6a0747f6c30729c51a0650f44205cf544c05aa6454050b6e6604f932e604cd0e1704c3cfaa04a912d804896d58048436030452fe4c0423c71e0387bc9503021bab02d8818602c6c413028c45e60232a61e020e053001cdc34701c11a8a01b92e2d017ac8250175633b015aeb2a01421c8f013f70f500f24c7100f0ac8a00b1ee9d008025d90067f26c
  | 5, 1 => 0x203679051ff1089b1fb4a9971fa656b31f939fdb1f726c781f2908bd1f16380d1f0afe921e2a06261e21485a1df9150a1df6a07e1d59fb471d1f83ae1cc275c51c66968e1c4845121c3662a41b34dd501a8899d919d16c1c1961c0c719503da118a8182e17ee9d9717dc747f17c72eb317ac2d6f1780e743177d42a71729d9ae17035fec1569d81b1560b5c31534e14d151b00d814e4373114e17f6b14aaf115145a32111444bfec14261f7113f3514f13ec8fb813b26aca13440c87133091d7132542a512b861511290fbdf1248cc7d12138c7011f700f711dea02e11be7b3e11bd14fd11aebffc11673836115068d210f548e4108efc7e1053e1370ffa40a6
  | 5, 2 => 0x2db204642daf04852d90a7812d9018ee2d899b652d8248312d2eeb782d1f9f952d1dfd832ced00792c74b8cf2c6568bf2c1ebd542c126c032b6fb0f52b4eb6922b08f9a62a8d530c2a515cd22a5139c22a4864a42a3a40212a18bc0b29b3af3729af50bc296b7fa329511f4629148de128ce51df28bfe75828bd84ce285ebec8282b5920280bc1a5274512d3272cc0872728012c26f72e6726b5479226a7362d266f74b72666a0d226625e2425f9094025a4e1572515df9725158bcd2494ee50246d031d24687af024428b632409778b23dee0d723cd725223aaa9c5232430f922f37ab022dfa6e022d3b3fb228943ca21fbe7552130783520dd2dee20d08b5f
  | 5, 3 => 0x3acad29f3ab48d493a7dc2f93a6557033a56cb473a45eda6399436c3398c4af4390ab8183900b608388d4706380e9a8037f3c48637f00ed03784c55b3752b62537410d893681e9be36778833366c5fa3365375f635fb64ee35e00c8235bec15b35bbb48235af8bf635aea99f3599dd0c357d78d935668089352d663a352cfbda34f336ad34e6641134b5cf813485f264347d1d463449230a343a82f433eeac9d33bf1dea338d6f713385d7e832dd3ee9328a01693228c17e3199483c317c0cbe317b6a5d317736083156455330f5713030d6f15c30a245bb30538efd30309e612f7dd14f2f7cff372f50c6d02f4a446f2f4762a62f2a99b42edabed12db9676b
  | 5, 4 => 0x435c31214344a08042fa314842f757b642cced9a42a285284278dac4426951b54263a5054247992a42435322423da06241f7bea041e53e0f41d238bc419796cd414d93924145ec33413454c7412b79fa410bb4cb40f6be93403015f93fd1babc3faf5dfb3fac56913fa41d833f91200b3f7ee48b3f6c52513f440a163f1b1cb33f0cb6f93efc428e3ee8503b3ee8234b3ee7df313ed1fd943e9611653e7856213e70b4513e47cf0b3e44a2c83e13fc263e0d6e3a3e05826b3df695d73df3d68c3d80cbba3d5e332b3d11f78b3cf4bd783cd183113c93b6d53c6d7e8a3c3edfd23c04827f3bf4b8043bde8a533bce00de3babeeaa3b916c423b66ce183b393374
  | 5, 5 => 0x51bd0d7a517d0016516bb42351633446514cfdb75105d4a6510254e750bf2795505cba9a50259b604ff43ff14fd684214f9ac4864f6731104ec2b80f4e2cde334dc3ce634d5b70f64d4e36f74d409d914d10993c4cfce6e14cce7e224ccd3b604c99faec4c96a8cf4c06f15e4bae70284b7a333f4b690d694b635f104b5b73414b0643f34af5a72d4ad8c72c4a78ae894a08587749ecd9e549ac97fc490c54b348fdad4348de316548db7cc648c8435c48a5027b4812c5714809a4cd47dce67e4792ebcd478954714770d527476543ea472fe0d04702a0a54632f94d458d3c43456891e844f1175844de4aaf445e8faa4439d394441675f243bbb1a9438bc7b2
  | 5, 6 => 0x62e4706d62b37f51620125fe617ce00c616457106140efe3613af93760ed763860da966260d2aa9360bdb11c607d995c6068f6425fceca525fc6b4855fae663c5f84236f5e766ae25e5c84d05e5c79c05e54b7295e1c37d75dc7e6a95dc3513f5db9c8925d9b5d555d9339bc5d4294b25ccaa3fa5cb29c0f5c7f60cf5c6551a65c13d1d35ae8011a5a28f893599be9b2595b8bde58fce7a558f770b158d92dd558a8d4e15882568d58795887583e93275822f56b580ab8e457e9b11656f2c0b256c06dba550d7fce54eb513a54e9d0575417eda8539e4ebb539a782553850ff0535c6ff4530cf04c52f2a9115231df1451fd11ba51dc1c3851befa8351be0d13
  | 5, 7 => 0x724724a4724405ac723cb2787223753e7216b7ce7211ccb072085f8a7198ee17718355dd7174e65f71453c50712fb5577108845470f2114870d0855270ccd64a700a2dd56fbfd4106fb6077e6f7f06676f4268d16f0357386e46de886e1321166e0b898d6dcc82bf6d4d34d56d2cccf86cf77ae16cebd6826cce95706c80a55e6c3d0aee6bc67a8c6aba946b6a68187f6a5b740d6a31991a69d196bb69cff614698577386977aa07693ba8176933aea86887dab7684dc07968402b8c6828421268175dc5680d6bb866fb253d65d57533654f0d20652bf96564c19003649596556487a7ce641ea6e56415375963d6d0eb635207816331a04762ffd8f462e978dd
  | 5, 8 => 0x7d8c72c27d8401157d7e04d67d5f9cd17d4b6c607ceb4d2f7c7bdd467c770f937c4768fa7c3f7d2b7c12f6b07bd345377bc458967b9d17f17b4852a37b26e8847b0534cb7af610fe7a69f63d7a45150e7a43111e7a20ead07a20963579e7d08179e11fdf7992689e79772173796e01e0792fc6d278cdc0c078a916e47884d734785e46d877a8a316779163037780031a772c3383771e8cd976f0f3e676e68c7f7653b28376347fe27631a04f7620a4e075fa811575e0a0a075793bff75786b807569191b7502a7c474bf5d627403c8bb739529187392713573887274737e1c6b736f90af7368674a734b7dd272b6cf2d72a1114e726716a3725af646724b11c8
  | 5, 9 => 0x899f0e71893a664a893747a888ee3fb188e024858885b73d88506cb3882b6609881c239088169b6887bd9386879a9f3d878757e1870ecf1586b8ae8a8656418f864f6ef68612014785e5e44185a280b08594e1358586ff328539529384de2a0684c85a9584c7db678497dfcd84955c3b8479cdb08474306784728b8a8470498d8426bc9883d393fc83b6acd58393876383835ee883743d628302796281f02b7e81e8b78881dd5bb881c61ba581a38afd8178088581687824815a6e8d813aa7c1809b275d802f39b78023d2b1801be6e27f95d5887f29dfc47edc77b57ed7b85a7e8dc6177e72e25f7e6c37987e4bf7ed7e319c2d7e1bb4117e130c897dd998c2
  | 5, 10 => 0x97abf9219791ed7c9785e30f97384db4971915be970a8a0296eead5196e0ac1196d67b6c967777c19650d619960767fe95e8f6da95c6f9fe95a57b9595a263ad9550f45a95150d4b94e005a794a7426a937436b09326ea5e9315334b92ba6fdf922e811291fb07d891f32e6891ed047191e5fc1691dfa938917b706a916cf59691169a6f9108c70a90f2c57990f1bc4f9060683e902b510e9002650c8feb91488fd2cf1d8fcfda2d8f9570a78efdfb728efd13378ecc986f8e7f07338e421c2a8e2400608dc7ccc78d5f6cc28d269c7a8d02987a8cd8b7968c5632698c4ddff88c2b3f6e8bf165c88bc33b658b92415c8ad8bb488a9d25698a7bf9ae89d0bcc1
  | 5, 11 => 0xa703d683a6d4e7afa6c65d3fa6c2bc93a6bf4a30a6b1d398a64c2c31a5e6ec46a4812f61a431b149a409cfdda3c9c8e6a3beac6ba3a48db0a2cbf7f3a2b1593da28eb6f4a23928b7a22255b5a1c5dfbfa1b9e964a171e09da15b6f78a14dce60a13f42a4a1365de5a071f659a01daf7c9ffd09e99fc97d099f6968aa9eff3fec9ef4cfa09e41c68d9dc496719da3978a9d87e7f09d4256759d33c2ce9cfca3949caf0c1d9c8e03f19c3564f39c05ce629bc637d89ba0f4f79b82adf69b4362c19b0b8d6e9ac38a2b9ac08b219aac79a99a73f18e9a371dae99d5173b99d373fe9973136c98e22b6598ddf76298ba8b57989ce8d798636a2f9838f87b97f54a03
  | 5, 12 => 0xb42b539ab421e819b3d214bdb346d3a6b2f02b95b2a0c1f9b2795f29b1c8d2d3b1affa79b16be9c2b14063abb1110a3eb10a5c9bb0f402d2b0e83068b0a0c06fb096e7ddb08ac90ab00fb95caff212a1afe15776afe0423dafd86d7baedebf1aae8c0102ae352b0aae16f301adec8aacadd94652acb469c0acb1d505ac9c6973ac793e16ac740ff0ac2ead31ac2b2744abb58f84ab90a168ab8bf93aab021b27aadcb08baa89b3a4aa66aabbaa269d57aa1042e9aa097767a9e72701a9e2a8a5a98eb00da98908dda9492317a933f88ea9121b04a8bb72f3a8b289c1a83d8ca1a8381612a82aea3ba80c71c8a7f73d45a7d5528ea7a79842a752e767a7253d84
  | 5, 13 => 0xc2410948c1d9958cc19689fbc1360f0dc098e022c000eaf6bf7c2cf6bf55ea1abe9b8a26be5a344fbe56c6dcbe4d9118be225e3fbe16d375bd8b7666bd8aba23bd80ded6bd783bd7bd59acffbd4a783abd34b5d2bcbaf8f4bc7186b8bc6ae2dbbc66ef02bc4c5951bc37e22abc284803bbdf6b36bbd8f720bb3ca8e4bb08f0e6bab4eb5cbaa32bb9ba9b0ae7ba7ba564ba6e339cba2252afba20438db9ac5d29b96a154fb9495619b93502edb927369db9147de5b91377bcb8ecc5c9b8a165b6b80bbd81b770fed4b72a090fb715608db6eb8024b6e41d8db698a855b66365d3b637cec5b61c0f1ab6082605b5f75330b5c55a0ab59c7568b49b635db469d263
  | 5, 14 => 0xcf674b16cf38e708cf2455d8cead46cace9d147ace8b2708ce127256ce063bcbce01e656cdf9d329cdac9c03cd02aab6ccc3fb9dcc922589cc91c2a1cc70feb6cc0be39bcbf2a73bcbf17afccbdf2bc0cb895779caf8cf2acad98c9ccaca33aeca82cbd2ca1ca1d9ca182c42c9f3bcdac9e2d8c3c9aeca2dc92ab3d4c8dc6665c88b7f7ec8697151c80e0e6cc7ed5c0cc7acf479c793a7eec6f83debc6059d61c5ae087cc5716186c522d70ec4a530c6c44fec05c40b8ec5c3efd066c3cd2db4c3c51a87c3c464e5c3ae0527c3a32d4bc3911ed4c34ce748c3493687c345084ac33b1bd9c3217e6bc2e40980c2db8433c2d61e58c2ab1ddec27c5fe6c26fae9d
  | 5, 15 => 0xdae42676dadc3aa7dacdbff8dab80231d9d275a5d9cf7792d9735571d95154d1d938a54dd8f0e129d8e7c5d2d8cd6ff2d8c58423d8923106d875a7aed81ab8f5d812cd26d7cbcd18d7b31797d7ac2c47d75b952ad753a95bd7376358d7076b6cd6ebbe2dd6e18691d6be52fbd639ae5cd61de8ddd5f509a1d5e03f9dd55fca90d52e17d4d4f9a333d4d21e11d4c1add3d4bd7d8ad4a29edad4a0e0c1d48d3964d489aea5d467c672d45ac8e0d4515a7bd3ff9093d3cfd008d3515d9fd3025240d2f1a7add2e365dfd26a4fc4d248f5a5d2179f21d20b94b4d0d12b05d0b19640d0b019e4d0af6dd4d0a78205d07328cbd04caba3d029ccead024b49ed013393b
  | 5, 16 => 0xe8fefd24e8e0a275e8d8a2dbe8b1f370e8930f8ae859f53be8224bbce7ee6dbce79f1deee7007d00e6f19beae6cd9da1e6b8819be6b45ed6e6716a08e5b781abe54a394be534325ae50dee36e4ec5c60e4685a4ae42cc949e3a80e13e3383b66e2ebd4fbe2c1c7c6e2074dd2e1b70ddbe168b24ee14a06dce132572ae12076cfe0cac861e0c038a9e0af2babe09e6f86e080a21fe05b7550e052a17fe002fe5cdfb298d6df4a2745df049684def088b3dee27dcade8f8182de253c99de05f8bdde0354d9ddce68e4ddc67d15ddb9b51add3dd664dd370ae2dd1dcda8dcbc4388dc7dae47dc1175b5dbc4f449db90e5b3db8fe4fcdb6dbd8edb39cd05db0e9551
  | 5, 17 => 0xf55b2ab6f4f3e541f4cb152bf4993efcf468b707f45cdffff3a7c391f344ef90f2d15d48f2d095fef27ed547f22f3d77f1e8cb69f1d7e83cf15cc175f12e7a37f0e91778f0c30e92f0ae7251f0a9b0cdf09ee744f09491dcf0908260f0834801f062b772f022270df007a167effb653aefcbab2defc2b2ffef930a66ef8bae1aef8018adef70dae4ef5ffb98ef5bb04fef40a8f4ef33493def211502ef1030ebef0cfeb1eeb1053feea19148ee86438fee4c00eeedfd1847ed95293ced0ee782ece55482ecc1a277ecc10016eca2bcc5ec8fbcd5ec4e8478ebc7f0bceb79b477eaf4fdc6eaa1568dea551263ea132764ea01ccbee9d629a2e9b2644be97019e0
  | 5, 18 => 0xfff81154ffed43cfffe5e465ffb29f92ff7f694dff3b22c8ff360fabff243ac9feffcdcdfeec4afffedd447bfea3bdfdfe76bb6bfe14544ffdc2d9b0fd83361bfd5508a0fcfc2bc4fcd584e6fc7a98e8fbe47356fb590021fae67a12fad6b5c4fac47a44fa985575fa899fcff9f76ba1f9e8dfe5f99a62a9f98e2d1df95303f3f94b1824f91adeeff8dfe5f4f8dc7881f8d8e1a2f8d342bdf8cfa54df8c216e2f8578d44f82ca31ff8106bc8f7fded7cf6eca0a7f6d701fbf69d6948f6752e35f6696d95f6188f2df5facdf2f58da7a8f58d74ebf58b835f
  | 6, 0 => 0x906a22c08e4a38308dfc8fe08d8769f08beeedb0883d206082f08e2080ea58f07c8b25707c31d4707b7eebd07885c5b07685c7207073fc5068628a50658422f065096c606457bd2063034fb06289bd1060de89705f836bd0589204305661106055d46810532dce4050b6e6604be587104b7f9e604aac46d049871030496729d0489c390043c24ca043905ff042f0bce03c6217203bef1230387bc95037fd0c6033350e50311312303074d0d02e376b602d8818602aa95ec028c45e6026b57e6025ffa9d025b93980232a61e020bd3ba01eff17a01c0ae8f0191f7cb0132efe5010bba9d00e9e49100be97cf00ab10a40064c3c8005483210018ca530005fa43
  | 6, 1 => 0x12b9fd4d128d2c2a128ae7971286439112564ce2121a81bf12185c6a121295f01210f72a1201859111f3001b11c4836511bd14fd11b0f6881139b21b10f82fb010e9d43d1085d3c31068a5c2102cef5f10273c72100462a20fe263470fcb30640f9f64260f91ff230f0d163e0f0bfb1b0eeeef0e0ea456d70e6dbea10e5bc2b20e4cd1600d70763c0d5432200d0d3a280d02b7ca0cc122b10cbdb3ec0c94b33f0c5fb18f0c57b3560c1ef7510c14f5d50beef6950be223f90bd7dc200bc198860b8848780b56238b0aea6c850a97c8980a2eeead09f7608009e2bbbd09c39a7809b421ef09aa0cfb0992e3040974d4bb093e0c010915bc03090f6918090d6eb4
  | 6, 2 => 0x1c6915051c53e64a1c3abc151c37d7fb1bc2993e1bc286ca1b9dc5711b77a9441b716d8c1b12d3491ad56ee31a6599201a4a54ff1a2c63ac1a0e1e0119d16ab8197507f61943591218ec160a18e7cd6b189eaba9189da5cf18907b541880f0241867c24b1866fd73183acace1826d9681813da5217d8bf0b1729bea216f24c1216e92c2c16da7eb916d439ea16a073f7168cdff3162a946a1616dc9b1569d81b1561ec4c1550d27c14e17f6b14d7b51a14d4992f14b0b5c614a74cdf14890877144f3efb1434b78c141da2f6141be86d141bd57513f09929137692ce137112781359a394135589a013511d9b134855ed133a9fba1309aa7e13066aee12fddac6
  | 6, 3 => 0x25e1205725bdec5625b95ee125aee3fa25a6262e257b7e52254918ad251a9bf724ea661424d6feba24cb56f324683b752460e841244818f024475399244339bc243c5d79243665a42436027924298d692401b1b123ea9d1b235e8ee923589f7422f7a82222f6327922f10c1322a99ccf2290289d226f4a37221a68b1220d77ad21cb459b21c6893b21bc96ca21a8620b2138ae5b2130c28c212704b42115b8de210e68ac20fd10f4209d2555205f4d0c200ae3ce1f8726571f55dfec1f33bf081f234ecb1f16380d1ef2cb391eed030f1ee56e681edc3e811ea518591e60d15c1e2ba0b81d8beb3d1d85073f1d7f08f31d4b805f1ceeb5ef1c81d7691c7fa9d6
  | 6, 4 => 0x2fd5c2682fd29bb12fbf27c02fb688ee2fb036f42f9c3b882f9634912f61f1a42f4a446f2ef4db002eb3570b2e71161b2e6b1e462e62ac372e440af22e307bf72e2c14012e2044852e0b8d202e0794482dee809a2dbe63ba2da2906d2d8b6b672d5ca2672cf6f4a42cd9fd672c829fe42c4520992c3561912c0c064a2be711222be349442b2a29442af0e8c62a9a34452a7c12ed2a4be9df2a09b96129926fd22951386429511f4629428c0529141a6229019eb5289e87ba285ebec82855d61828526206282dcdac27bebc302780e5cb274906822729d2b427187daf26f72e6726b547922696846e268fdc66267c5f24266c909e262f66e0262e66162627e4cb
  | 6, 5 => 0x389bd8a138789ff43854fd27380a1a0a37cc19e237c5602337c0240937be540737b700d337967b253787a8013763a41a3737592a372bad463698d419367048ca364af261364724a53636291636258598359c7ee4356aaa2c352342d83515855534d8e96534ceece734b0cb8f3482e162346b23da3460836034333bdf34144dbe34073bd233eec38a33a39b28338e9e3b3385d7e8334dcc1d332ec1173315315032f48ec932f1191432e6b4193264203e325ff70832519b953225ed0c320ffb4d31efdee731dc6e6d31d63aa631d6179631bf1df5319d99df317dbf243164d71231609b60315e8b56313b98a830e9a17930e4b5d730a1e83f302e860e300075bb
  | 6, 6 => 0x3fe444983fe0ab7d3fd9bb9f3f9b392b3f6e5bb03f6cf4ce3f621edc3f1d5b413f0f42f83f04b6753ee601e03eaa30213e8218563e67f4813e3e18a83e23653f3dd853ca3daaf50d3d5665d53d4a409d3d3469ca3d29a1b63d1433643d11f78b3ca95ab53ca423a13c9cfad33c9ca5083c6b41e53c56887f3c2e5c0b3c22e08b3c0ad0383bce00de3babeeaa3ba1a1713b49ff043b125f053b0cbf523afe11df3aef42e33ad6fe5d3aa316733a8e0deb3a4b07763a3ad1313a3578003a2d8c313a1299693a0ae22f3a07545339c2a12f39ae5ff139ab8daa39ab2092398fc01839857f72396c74f239589ce0391c7cb8390f777338e7d91338cd20e638ccfae4
  | 6, 7 => 0x48e2c85248e1fe8f48caca0748b79b02489bad8a489b10c6487b9c6748795b6a47f5801447b69bf24792ebcd475698904729a48e4715fddf470d064d46ec485246c56f25469ffa8746995043469194cd468681c6466d2e0f466d011f466123a24656db68463ec61245ccacdf4598d9fa457eb7a6457b73ab456979094539d3b2452a050e44dd7d8b44d3349a44b0b23144a256be44674596445f6f7a445660e544439571442eb198441894a943dfabe243c3bda643664e29434e491842f19a6e42b8cf20427630044222aac041f448da4188c1e54182401c41790f1f4169a65940e0566740b22f5340a33cfc408b1623408137204050bb404041501c3ff379fd
  | 6, 8 => 0x54e04eca54db5ea654d6310d54c6eb2d54389e0c541ed8c053f9558e53bd633d534617a152e83ce452d9bb1d52ac8b0d52a509795200147151fd8c5d51be297251aefe8d51a58dc95171b7b9513d89c0511a87ca50ff824c5080b859502b5604501a83374fabd24a4fa4d6cc4f93d03a4f6e8c544f5a4ad44f57f8974f1921214f13abd64eeeceea4ee958f44eb239ba4eb01e754ea39c134e7adee24df25c9a4ddb3b454d9f0dca4d90e9c34d2fc3374d01a63c4ce81bff4c8880ec4c6898454c17dab44c06f15e4bc1aa0c4bb056664badc7c14b60329c4ae87ea44a7d12704a6571454a4e74df4a3b277149a1ad7049a10af3498510814930fb3048fdad43
  | 6, 9 => 0x5e779e865e1489535e046c605da5d0005d89348a5d8012905d6197275ce7f7165cb8aa245c2dad305bf1c61c5be3b72f5b81b6595b1f599e5ae5dcc15a95bdcf5a934b6c5a507e4459c0120a599be9b2595e5af25919e2685911f69958fdc3c458fa5a8e58f770b158ef21d358ee850b58d80d3d58d652b458c2679458b80299588f81a6588eb700586544815802c03457a41dad57a2a2bc57791dc55775563357098e9e56f5ae8a56d997ef56c0347756bd89a056b02aa356ad6a62569c8b9056832b8c56664a68564c93565634419555f861c055dd411155b299f755a81a55558ed303557b7abd556d1f4a556b85ef554f6acd554c01e75548ac37550d7fce
  | 6, 10 => 0x67b21269677af32f67797d86676407166743729b66f5d4c366d4d2f866b42c98669f7d9c662bd7b8660e1e66660dae8f65fb48b665e1579465e0e92a6591b3b965868292655e10cb65482f136501c492648e2edb648bc13a6432baff64043ea363fc720b63f4caac63d6ea0963d6d0eb63a699d86395b1f4630e466c62e41c6962ae11296294660f628c68fb627aa93562446dd5623f71866219f6ab62164d6d6208524c61fc8d7361d8d64f61af845961add667616ac5b3613ae370613a141d61163c3c6102f4e360f5265c60d8382060c0382e60a495d360877a8f6085dbc96081c5795fecd8325fcf43655f3ff98c5f2fc5e65ef01b2a5ed2d30d5eb9536e
  | 6, 11 => 0x7215efc071b15eeb71724203716248b47140d653713d99cb712fdddf710a550c709db38b707c69826fd0091f6f83c5c26f20099f6ef109eb6ecf34ec6eca9dac6ec079dc6e9a9d966e8003116e4d28df6dd999856dc791a46d6940746d5a53076d58f2016d4cbe696d1b95f86cda959d6cd921256cbf40b06caf61d76ca34cf36c8dbea86c3153126c12b7dc6c10cd336be43cfb6b5938b66b4d37b46b4af4de6b36c96b6afab7366af2cb676af269be6aecbe5b6ab67e1b6a694e416a6259386a2402bd6a0382f469c608fb698d0c2f69762fd4695a49c7693753596910efa06901bde068f6c7c068c5e9e468916be6688d45ed6884fcbe6874cda5684941f5
  | 6, 12 => 0x796be63e796a729a795c3472794d8c55792fe1c679258e2178e54ab578cf563878a25ada789c38d67881e181787657f97870e82677e6f97577d9bdef77ccec0c778f0ba9778900f27787e0bd777e1fd7771a614f770d051476c7e3fe76b40db07627cb17761fdf4875ff193a75f296f575e66d1d75d4341275b3601675a40bc0759810aa755c52867539d01d752b74aa752a849574a50d0174984b0e74902caf7480d3d074677af474590d757458bb5f743e165d74064f5d7405833273e5e82373aae876734be359734b5860733cc63a7330df187328f349731d9bc0731cf0637316c80a72f94ceb72c755ff727696507251cb877247a35a7234ab517217d8af
  | 6, 13 => 0x82dce69482cd307782c163b582abb2fc829619e2828ccf4c8261afec822f41f281f6ad4781f04f2081eed41181d4234481d1deb181c9f2e281c7eef281c6a7ac81b45b5e815dfe6b8153457b814d6486811ff0158117467280f2dfb480c14a4380b4a4a680af5cd180a3a123805f02ef8033d1dc802f39b7801559427fc2ee527fa9ad2a7fa7a65c7f8aae677f5f3d377f1640d77f162ddf7ecf792d7ec4255a7eaf51487e1bb4117dd934a47db5bc987cad49567c6365397c17f2a37be04e037ba6faa57b848e5b7b536b357b4ee99d7b2ab3117af0c72d7ac588ce7aa5e9a77a6c2fa37a61aa097a56e92b79e24b9c79da5fcd79cfef9c79772173797185df
  | 6, 14 => 0x8c9776858c305f5e8c0697538bfeab848bf7695e8bacef9b8b90515a8b7324ea8b60daa98b53ba8a8b2dd0538b1189a78ae296b18acfdfff8a9281028a6eb9158a31b18c89c874a889bf670989aed86c89887964896b1c78894af9798919d9c189189f2788ee594f8860987f88506cb38843521e883f882087c655a587bee915878089a387789dd48739488f86ed849386b042d1867efea986716164863508a8862407cf85edaaaf85c27ada85a091e5859e37c8858823d7856a2932855da7438550091985357a608526880984fcb60b84d40b6f843bd4ea8415d88183c2fd2c83a8bb118370973b8364ef38833d4ca7832851d28320c26b8318dd7e82fada94
  | 6, 15 => 0x942d19c8941762d59405756393fd2d4a93e286de93db43a4938db9899385cdba93800c33936d46a0936ca4019348193992e46e7292b47f7092acde1392a89dab929678d79285ab5f9244244392322d099223d5e391ea2d7e91223d3590bf441e90b151ce90aef7f09073b05490731d85906ac0ad9069c14a9031bdab902dcbfa900a95118fd54a878fcf85108fa02abc8f7dc7218f6e0b358f42715a8f3d14788f377cb78f3528a98ef820fc8ef61bbf8ed6538d8ea91e798ea5022f8e8d8a4c8e8731c38e74619c8e4314e28e3f7ac88e190dc18e0106848df7b5ce8db51b7c8d96df1b8d3482c68d2f93368d2d1e438d296d798d05ac678cafea5b8ca5e593
  | 6, 16 => 0x9d726ce09d4921479d16dc949ce196b59cdfe11f9caaa0c79c99eb1f9c8d34b99c6741399c588e859c35f1129c2768ba9bc42bb39b6a94ea9b5c9c6e9b2f12d59a3f4db39a35e5049a0a00439a0787bf99d5173b99c05aac997d9f7d9978164699780c3c996e18eb995bcc949934b364991a89d298f1d36a98d8949f98c2920b98b3bfd5989e055a987ca09b982aeafe97d8addb97ca190497b02ee29794a00a9785e30f9757acf197526026974c866f9716b1ad9710922996ba7eb896a2d67c968c9013960b80a895f7f40795d4f21195c6f9fe959e892d95860a2f9578d28c956f9637956469799552f7f6951b6f7494c5a5dc94a371b7947a9a0c9461285e
  | 6, 17 => 0xa6c2bc93a6841dc0a65c215ca6419ffda6406267a63a8704a6319f7ca5faf07aa5d2cb4ea5d19baca5bd5f2aa5bc125ba5b4c229a5781b63a55f001aa559f2caa543833ba5404610a5300429a4f3cfc0a4e4dd69a4d99432a4cc9810a470233fa46ad70ea4051082a3ae418da3826ad7a3736637a30d4d41a26a994aa24568f5a23a7cd7a228c507a1f0efb4a1c6ca47a18718c8a1609fb8a13f42a4a10b340ea0f8a6e2a0de4575a0baf7ada0b5ba26a093d00ba0670939a062d5369f9b9e089f67e70d9f66b86a9f5f58909f49c5ed9f1172df9ee91bf49eb86ca49e929a049e8f67d69e7a7c519e403f7a9e37399c9de1a5ff9d9640079d7e8b7c9d7cd1db
  | 6, 18 => 0xb008ff98b002d1d9afe6fb30afd082c1afaef8bcaf7c1b19af33b28faf0150b2aee844beaeaa1b58aea949aeae5e6c28ae495408adf59f28adf1bda0add10a05adc1e8b4adb5d25ead70886ead5d5945ad3c324dace23b4dac6dc52bac6d0390ac66e544ac4c6c59ac355d76ac2ead31abb03f0aab95585aab856e8dab6d915dab6b44fbab4ea6baab40601fab00ae4aaacb8ff0aaa6aefbaa7ba627aa66aabbaa226dcaaa187b12aa1394c8aa09cd9fa9d056aaa9839c6ca94d20c1a9462b81a9388215a90f532aa8fc8faca8ad69c2a87d017ca8528ed9a81f03bba7e69052a78f0814a78582a1a77f607fa757589fa735137ca7315c36a713704da6cea3c1
  | 6, 19 => 0xb8752a0bb84baba3b84036fcb80bfaa4b8064da0b7d243c0b7cf2e66b7b3b732b785d43fb7818fa0b762f0afb74dab72b7310097b72d8d5bb70b8c48b70a79bbb6f9e15db6b7f65eb66365d3b651d269b644fed4b60a4000b600566cb5f80412b5c42160b58372c9b5624765b526a223b5213178b50e62f8b5067729b4830305b456dbe7b41bdfa3b3fe1beab3b6144eb3999904b3834afcb36b98bbb358032eb33a6d58b3280c7fb3157f3cb2b16c8fb282b625b26530efb262fd28b25fa2ddb258c84db21b48f4b1d1db1cb1c9ef4db1bb93dab194ffe4b13a7099b128f961b1178c07b0f402d2b0d6726db0cb377ab0b8d662b05d3702b01ba4e8b013cc53
  | 6, 20 => 0xc11dcf80c0e7bd30c0dca36bc0ce33edc0baba4dc09ef164c026438ac0067883bffcfa37bff50e68bfb5baf2bf9be436bf912d8dbf86c7fcbf8267b0bf81ba83bf74123abf431b9abf3290f9bf2934b4bec1868fbebff4acbebd7ab0bebc2d59be9c53b8be56c6dcbe24dce1be09b4eabdd821b0bdc706afbdbe2cbebd983225bd8d03d9bd516973bd4a37debd30c240bc503719bbabc2ffbba6c5edbb751c4dbb4b8ffcbb36063cbb0f72afbb07c346bb02a347bad57911bac393ecbab02339baa62ab4baa304f5ba6fbee4ba5ad742b9fe3cfdb9f43a64b9c3fe32b9b16416b9968efbb98e8086b94db0a7b931e05cb91377bcb8925b26b8921e51b8754f88
  | 6, 21 => 0xc7cea5e6c7ca89f1c7b6b3a5c7acf479c79c288bc79c0d3bc79aa72cc79a72c0c721bc3ec71bc42ac7101a59c6efb196c6e74602c68111f3c66c9accc66432ecc6178718c612ddb5c611f8f9c5fd9e63c5df1223c5c63353c5b0aa26c5a8be57c5820377c57bb48ac5375be9c50f97f7c50a7bcac4e24dfcc4db5d1dc4d3714ec4ba6a74c4b993a6c4b76331c4b05e06c4abb28fc45b51bcc44518aec41e0c58c402d5f7c3cb479dc3c967bfc3c7f216c3bd64d9c36d2b95c331bb97c305114ec2e817d0c2d61e58c2c539c5c2adf22bc2a61625c2779b01c251d361c2449abac1e81418c1e02849c166282ac15ec1b1c1570373c1339613c1309463c12d900b
  | 6, 22 => 0xd11241b8d0e4eef8d0bf6d1ed0af6dd4d0a78205d09b624ed08b4785d06a7d21d0614439d02401b1cfd34420cfcbf3eecfa901b3cf94d4b4cf2455d8cf15ca8fcefb553dcea4f498ce9f394dce8acc57ce87925dce841e6dce5cfd57ce4bbfb5ce46469cce1e91c9ce07a968cdf9d329cdf91d87cdd2c1e3cdc5d776cd32e650cd144f15ccb8ea5fccad6899ccac53a3cc75139ecbf3b2d6cbda15f4cbd2908acbcb429dcb975ab3cb8cd0f8cb829b85cb49f85bcb3968f0cb370373cb32e2fbcb27f900cb1da97ccb0dc3f6caef72efcaa0386aca52abf7ca210bcaca10c0f8c9e0f250c9c5e71cc936b8d6c92795b5c9267799c91a9387c8baece1c845fac1
  | 6, 23 => 0xdc4d6411dc121738dc0e8c79dc072e4edbcafc70db830b27db76c35cdb71ee7edb6b4eb0db55503ddb402b26dae42676da68e4f3da5e858cda58f374da21d43ad9e7b486d9a7fe54d96d9faad908a030d8e8c029d8db72fbd8d1cd1cd8b4ee15d8807857d7d09b3dd7c9f8c1d7aeaabed79c8e39d76592c4d758ee89d739ff5bd7376358d70ded35d6ec9750d5e24e13d5aaa902d5908825d58276c0d57eb0fdd54e1fabd503dca9d4fa7943d4895efdd4481521d41b6608d417035dd40a8e56d3e33b88d3b08606d377850fd37658d0d35b303bd34f4c29d3229a7cd2efac8dd25ba56cd25733acd1e609b0d1d7174cd1d275acd1c86090d1610ad8d11a8567
  | 6, 24 => 0xe7e6b1b9e7dec5eae7a1aea2e77635b0e72fe04ce6a8545de6a6de37e6a0a0b6e6775f4fe65eb8bde6100aade5c07ab4e5a00752e56aafc1e50745d4e5059a75e50174b2e4ecbad3e4e4698be4a0a35ce48154ffe42122b1e349d21de3331b67e2f1a3e3e2c67b84e2c2769be26c3903e269044ae1e0e4e9e1dd0a44e18bdabfe183eef0e174fc99e16d7a84e1545566e14a65e5e121ab80e0f83345e0acc784e0120207dfdfe77bdfdd9d34df6f2322df32679adf232f78df0fd845dee78a14decda510deacec50de8f8182de8f1300de666465dddf17a1dda8a1eedd93eb79dd765074dd6e64a5dd53f4e8dd417d0edd370ae2dce55545dc7dae47dc59aa6d
  | 6, 25 => 0xf1e8a254f1dfb71af1af2564f16c2f4cf13a74a9f137e23bf0dc3a48f068d891f05d80aff029b834efdd3853efc2b2ffefbb1891ef4cd18bef36106eef211502ef08b4aaeedc8d8ceebcda60ee9983a6ee63690cee259996ee23debdedb6f9f3eda2a1ffed3c5f7fed376bc3ed1de3ffecfea5d2eceae294eca0f1a5ec92cc0aec6a236fec16e3e1ebd1bea6ebb1a71deb88d322eb7f1e87eb523aeceb2cebe7eb1dd068eaec1f39eaec09c3eaeab69eeadbca4aea902df2ea48835fea380d36e9e75178e9ca96f4e9b772a8e99f47b0e99cf978e96a638ae939ebd6e91d4d95e8cee4b0e8af1290e868abd4e859f53be83cd51ee8034ffae7fcf376e7fb642b
  | 6, 26 => 0xfa301ddcfa301a8ff9fc6be8f9f76ba1f9c8cd3ff9c0e170f9b4d14ff9a9ed30f99168d0f8c81a78f8c02d75f8a656a9f875dd4af8584b56f843de63f8156034f80c3bc3f8055e75f7eae06cf7d0dc11f7c91738f76bd6d6f7687644f7508901f717e83af7175675f6f65b19f6f5b8b8f6e9dcbbf6c586c8f6b5e703f68c4563f6845994f67ac6d2f655f61bf63058a7f62828bdf61c9416f5e8ac2cf58854ecf58640ecf535d4def517a149f4ce369af4cb152bf489cb05f449afd7f43243c9f3d3624cf3d1b21af3befb04f3be35adf38b728bf366cd84f34cf41af338b215f333b5c6f3336472f30c7d86f2b5ba17f2b40e1df27c52fbf2544bc2f22f501d
  | 6, 27 => 0xffe3fa89ffdef60bffc22d8dffc1dac7ffc03c01ffbd0d8effbba740ff95499cff9461efff8ee1d6ff630a87ff401c19ff3fbe5cfefee09efee34fc2fed2eb3bfebade98fe47493ffdf2ee4ffdf2dd3afdd98e4bfda2f615fd9d6d01fd3b71c7fd1e2e4dfd10c980fcc38209fcc1e8aefc8998adfc72d731fc403e86fc0bb971fc082dd1fbe1bdd3fbb44ba4fb9b8740fb6ff64ffb5d9281fb1f5158fb10f2eafaff691bfaf7c734fae231f1fa706788
  | 7, 0 => 0x29511f462941749e28b679ec28220329281e720c27b9bfe126b46278266f74b7266c889d264668cd22fed1a022c1e95420bc0fdd1fc249c41f7d4f3f1f16380d1ea802361e69702e1e525b981e50a10f1e2551cb1d7d0e8f1ceeb5ef1c27b8bd1b8aa26a1b578f6c1b2ce8521ad5fb6f1a79258e19d64832199f5f93184e1a8e17aab85b15fb06b4151f25271463a74f13f52d3d13195c2511bd14fd113bf867105d54731058cbbe0fec26080f837eb50e6dbea10df3a9c50d0dfe170d0d3a280c904c3a0b13579c0afc43060a4d82f50a26f5fd0974d4bb08f6698f08211c8607d6cfc0070d327e06257e5f055409fa03254368019d2ee600514cb8001d64ce
  | 7, 1 => 0x55e50f085560412854b1cb1253b9c923522a38b650ce08e54f96a2a94ee56ad34e94281c4dc3a3e64cee56dd4c67d2ee4c5a1acd4ad7f59e47dfadaf4769226c4543d8694523fb854490575343e318934207508d41cff51341690f40415bb28040b192b840a5016c4093c2373fd137863f4a3df73e9fdc7c3e49a4933c94afaa3b1e5a1b3ad6a0e13a0a7b0a38df28253845e13f3742f58d372bad46361a5168361801e63414ebf133445ff732d3405c32ab71923275c69a31c1c236315e8b5630b117c62fe39c9c2f96325f2f7dd14f2e7c0c3b2e71161b2d4ee8da2d2c60c42cde55712c4f21532b490f632b00d0ed2a7c12ed2a4d930029bbdef92982f0a9
  | 7, 2 => 0x770f4e3f764585d575294717736c0bfb71afabd1712a8d65704feb47701649ba6f92c96d6f841bfa6f54f8096f367d346ec079dc6e312aad6e245b706e1e5c2d6e0b898d6caf61d76c3d0aee6c18702d6be726d86be43cfb6b37ad856ae1d4516ad94e756abc33316aba946b6a2a836969676b8f695536606894e69f67b4cb32673bdbb865894a34648bc13a63f4caac63bbb51462f7203662ecbb3b62c36fa2618cfab160e4e3456011f9b35fb0335f5f84236f5e59933f5e5072d55e2e0e305cc2a3575c34cd135c2e03685b7242625b4f406c5b21c40c5ab570fb5aa47af9592eb58e58e6f25c58c2679458af97845767f31d57661a9f57647bd9564c9356
  | 7, 3 => 0xa05fc2c49fd341cf9fcc52739e4c1b779d7cd1db9cf4740b9c66e5ab9bbcfe5f9a2d7b7f99dba3bb992ad461990f53ed989ce8d795d2cc11959813a0954642499515d9ac94c2c69793b7475f9398e0249345e14992677485916e013191223d3590b3b74b9069c14a8f5b40ab8dd2e6d98d14c11b8c7d293d8c58e9438bfb604e8af602e589bf6709889a1c76887f5fa988506cb387cc21bc87c4cf6d86981ddb863508a885a091e5839f2b3c82ab109b8215fd6d81f029b78140b06480c5dacf7f6e88bf7eee0bb17e8dc6177e17e89f7d809bfb7d2e058d7cfbddfb7ce14cc37cb1f2f17cab4ef27bec58c87b72526d7ab5bcec7aa1ce3779cc812e78b4bbb3
  | 7, 4 => 0xc12e99ffc0a4267ec079b776c0662372c0049087bfced975bf55ea1abf431b9abf3b2fcbbeb7bba7bdd900b0bd299b96bce62531bc666fa9bc0693bebbfea7efbaa807cfba91efa4ba4884f5b9e3b15eb9bba6c6b9ac9224b8e659bdb8a22e58b87c77f8b7f6a156b762f0afb6945b02b6769e81b5e349fcb53566ecb4b05ec9b49b635db331484eb2b1ba1eb1419ff1b066581eaf19960baeadce76ae64744fae051815ade2fa2fadd8816dadb72379abe51739aaecc24aa9df3dc2a99b710ca8c42078a8a88f5da86bf23ea7d24483a6cea3c1a6a2b5e6a69bf9dba5a6b4aca4a088c4a468a341a409cfdda2b1593da25fa3a0a23928b7a18c6593a1454acb
  | 7, 5 => 0xeb6ff03de9a3dbc4e6a1530fe631ca24e4fb2e48e4568cdce2f6cc52e251e373e1e36360df155b97de17f42adc6c9a6ddc1ac252dc0e4c9adc072e4edae42676dadc3aa7d9c98d56d96ae784d946d8ecd8f0e129d8d3f1efd869ccccd8534a6bd8344ba8d8077a85d6965d35d57eb0fdd55cb1a2d503f40fd4876499d1cf2b62d1814d14d122345cd100744acf291408ceef2316ce900a5ece7fd506ce6c23d6ce52c4facdfe2061cd96d6cdcd39c9f0cd3587facd02aab6ccfd8431cce2aacdcc603af1cbd2908acba2ea2cca5afc2cc9ea7394c9b67325c88b7f7ec7862215c70ba5d0c67374c4c580489ec53c7be8c5375be9c4ba6a74c203e708c1ba8ce1
  | 7, 6 => 0xffbd0d8efeffcdcdfe66fc6bfdf2ee4ffde5dfd5fd6f68affc6db732fb43d8d8fb17a60ffa9d9133f9e8dfe5f9818a2df93d6d4cf8267fbaf75132b1f5ee16f0f51082ecf3d9f264f114d409f0bec9aaef882dceef362d54eee94432eeac7819ee32119cecfb3426eba9b53beba23326
  | 8, 0 => 0xe39fa026e269044ad7376358d5d7a2ceceef2316c3e14ac69dcd98c6974979bd92b4184b8fd54a877f5dffb962f72036569c8b9034b0cb8f3385d7e8258c480e202fbf561f16380d1e29e5df0d59fc0a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2a2648806000030100314c0800a09920118036494048404000028a6480c6000000108008810000a82464980000d4100063000020a09192600000000000001000000000508080149344403000020a8219260000514c9008c000080a00649800000000080101001a82000460194104121010000003024649800000000006101000000010a202000000000000c0060024649800000000000000002826498860195100121050000000000010808000e048c9300001a820014600000000000000400a81920118000140324c0300
  | 1 => 0x1a26480c6000020500214c00006a88205180000003140a2020000040900408000000a038810006810220980000003440820400000801924080004410018c0000000000000100016400c9300002a26488260000000c130081000001926410200140414c9300000040919260000244d0100c0000649a2031800014032406300002826480c60000500c5028c0800a018a0118100145324c0300002020919260000000c912081000a018a07181000c4048c930000082680806000035500324c00000021062901000d424440300
  | 2 => 0x4080440400000810288100000102011020009410402300000002401c4080000081020810000000405102000c900806300000008018a4040000105324800000000001081000001440220400000030144000035440018c0000288a001180000c92040630000192428046000010012104c0000000040310000000314802020000c0501c6000000010018800000018a6010100000400c92020012a09082600001000a038c00004aa0062980000d410402300000006401c4080000002038808000000c071000015110006300
  | 3 => 0x6001440000000c500880800a21020318000041410c1300000000000c2060021504324c000042a084098000095410c1300000008498a4040000000038410004a88003180000003200a20400000861024080025440038c0000208140718000040140023000002c488806000030406028c0000649a2011800009121440300001aa090826000010440028c00004a08220180000d024041300000006480c4000000000020408000001407100000000000a104000006880440800500d1214c0000001a040902001401440a302
  | 4 => 0x82090806000000091008808000000001081801413140230000000091824000000051028808006a82203180000003440a20200290829826000000050008800000019207100000002048020200000629904040000000008410000010001101000d524440300000000501c404000000803881000001a240102000000080a20000000288044040025441038c00000002464900000d410440300000000918a40000540c9104c000000022051020000034041200000000918a40400000800088100068992011800014430402300
  | 5 => 0x820101c60000104d1100c0000001a020100000c10080630000000010144040020500324c0000000242090000095400853000010a0919260000000d0204808004280c07180000411000e300001a8208146000024441100c0000489922098000000120022040018a030146000050085008c00006a902031800000034002202000008000c4000000090018810004a8800118000141410c9300000040301c6000000051028810000100c0518000000404c5202000800101c60000000c5038808000019201102000020280e300
  | 6 => 0x82648046000000080038810004a0820318000000344022020000020014408000005003880000000040710200041244403000010a6480c6000025041038c0000209922018000148404c530000000001002040035041018c00006a20a409800000032402200000004081c40800500c9100c0000000040710000000400c9200001a042882600000000e0288100000188031000000002802202000aa8019260000000121008000000024429000009504406300000004081c4040015402038c00006488001180000004004d204
  | 7 => 0x6888040000000c902881000000200710000104400c93000028a6080c60000044c9018c0000001926210000000244022040000060004408000008002880800489a020980000400080a300000008011a408000008002881000a218203180000d524041300000000500440800000c90388100062804031800005132402300002a0208146000005406038c000020020031800000031481202001020100c600000000002840800002026490000094048403000019228804600000008102880800a8082071800014834441300
  | 8 => 0x2a0301460000240c1104c00002a82464980000003040220400000408904080035101214c0000001a0051010009541081300002804880c6000032504204c00000021a40102001403140a300001922000c6000000010028810002082464980000000400620400282428046000010406038c000000090051020004130440300000002001c4080051101324c00000020a05102001402140630000000688144080000090008808002a804051800009134440300002884081c6000010402028c00002002464980000400180e300
  | 9 => 0x6000440000244c1100c000000024409000000002408204000006201440000240c5104c00000020a01102000810080e300001a84888260000000c003881000a018a01180000000400a2020000060014408000000201881000a888001180000151400230000080030146000032411018c00000010204101000001000220400200091926000035441100c00004a8a20118000000404c820200082628806000035485008c000042804031800014014402300001aa200146000010481100c00002099203180000000200a204
  | 10 => 0x1928010a60000000d10188000048992201800005500806300000820100c6000010485100c00004898a20180001442040230000000821924000050109314c0000a010a07180000003040a20400000001822080010002018c00000002064902000003200220400122408806000030402028c0000001826010100000324c82020028a4080c6000000080038808006a880011800008132402300000006081c4080000009020808000880403180000003400920200082030146000034490104c0000001a001102000d514402300
  | 11 => 0x2081c40000000003044080000182011000000021402200000002001c400000005100880000000000308000000044062000000000192204000004002880000000822010000000000c910000000620044000025441100c00000018003100000002400220400000408804080020412324c00000000064882000810180e3000010a0101c60000500c5018c00000021804902001443040a300000000500c408000000e008810000b02003180000c50080a30000000680144080015410018c0000001020310200000324c0200
  | 12 => 0x6290240000000c52148000000192209000000021481200000000008020800000003004080000000400820000030441200000000010220800000c9214800000018a011000000030440200000008210240000000910088000000000408810000034441200000002081440000000d12048000000208609000000024441200000004081c4000000040018800000018203100000002040220000000001902080000100214800000010a071000000034402200000006090a4000000000314408000000060082000000000e102
  | 13 => 0x1882000000000024410000010a03100000003140620000000001902040000081018800000020a409000000032402202000006081440400000c510480000001a2429000000010402200000004088240000000000384000000000040820000032440200000008498a4000000040008800000018a051000000000002100000004088040000000001204100000192409000000021440200000004808240000000c5100800000012220100000003040a200000002080c40000000001244100000200629000000024406200
  | 14 => 0x1044000000000608800000000040100000000010220000000002144000000000628800000030402202000000881440400000002344100000182409000000000041104000008098a400000000003441000000000488100000414c12000000000014200000000013441000002126090000000000c0100000006481440400000000184100000202429000000021441200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xa04c1602028480a0201044200f070080a0d0602c1402020081208038180a04018080200
  | 4, 1 => 0x60881c211007c0c0e0400822110f0740a1c05018181b0d0143218030302e150b054200b
  | 4, 2 => 0x17030182d160081c05010541405028ac000c150a4500c138544c06070400425050084823
  | 4, 3 => 0xc3501008681f198c86202040c0182f
  | 5, 0 => 0x2580894490b0589047231140444218548402209007e3e1e8f0763a010e4040d1c0dc6c08
  | 5, 1 => 0x308ec10602f960bc5d01170b65a2b964b0572b154a85306148a2422813c9c35268202a4c
  | 5, 2 => 0x3a9d0e67238830e05b378546a6e369b0d66a029a4d06702998583b25120c85432990c662
  | 5, 3 => 0x37a186602428f1080841a090280369fcca7e3e808f87b0b1e82c79011e0ee4d1a8e89076
  | 5, 4 => 0x40a508e6934a4d2467041e4765a0112d229047a391a8c458c114540f9d5128826808fc87
  | 5, 5 => 0x10a8942372e280fc9f4f0f13a5e2a270ae9b4d264180526809306144a5d2c0b4a858ac16
  | 5, 6 => 0x469f8ce02268095a7e562ac104d551e00a8f20aa418a81e29c6a8b042994a3545a91464b
  | 5, 7 => 0xfadc828b5b2d51a1f5a2cd649d3115c10350884c4c532a2c4d6b01d9f86e0857ab95268
  | 5, 8 => 0xb2c14c212d2500abe5ea4978021d03404353c2ec82ba010b5343c5c96810025c19c2c31
  | 5, 9 => 0x932134c754984c2c6028ec147462b10b2c35300984c16020c940230904ba3c2f2fc1a7e
  | 5, 10 => 0x2b3517602098b5a6082ab49a226681819ece47a599a89513302ccb483282256648081037
  | 5, 11 => 0x6f8646a83580f9bc5e6e971b8db5129d76da0115d6cd947b60ce656ab5cc8d63130876d5
  | 5, 12 => 0x30acc6ae91b951ccd8190285e3441a9c62e873b98c2e57229816e366234f8e233b85c096
  | 5, 13 => 0x793c46a3c78055de55469149aaa773b4c2361a82c643f3d0f8ae02761e564eb22ba842e8
  | 5, 14 => 0x20a9810882c0f9eef6263d4208b51235348f188200a817a15ca2f32b938764d22151b238
  | 5, 15 => 0x66b7496fd4d298f0ba391946afc2294d68fb368656c6a2cbe8bcab26be4ae7c7c0853402
  | 5, 16 => 0x441524570b33609030605cea5354c09ca3b32185cb0180120de8b5b22dfe9a01150bafe
  | 5, 17 => 0x4a2cd0c72852999a6230a19350908820040b09854786d0b42032756cc1cc8a601418787c
  | 5, 18 => 0x8706a1a475db586ab646c142c1f5d014608b6cae06e3025bad108833c301421083dc630b
  | 5, 19 => 0x400a2c57663e02c943086da00c3ac5476698a00a27123c8c8886f668c5a11140c407f0f
  | 5, 20 => 0x8f4746a0872808a83b8e121691b66b414a0253004cf1a1a9fc049f20c64b2058c45d06a0
  | 5, 21 => 0x3490524ea6817644570ec846f0d2a00890301f1f9ba369047c9a16358e906a610820d03f
  | 5, 22 => 0x49044849f08b3c1a2f3c29c6f2666820644d928c40408559524815918b4761f1a8656889
  | 5, 23 => 0x525254416c9854c7e660d8108930ca54c532bb5842eb94085f0d00b0c89a5493a51168b
  | 5, 24 => 0x1b97262d806151163c6b35660190a4bd40675a4b8e48b2a2314c6996cb1a402220225602
  | 5, 25 => 0x9d808a854464e8049a3dce6713770cd8693501151280c6c176685899a7e6457040d5869a
  | 5, 26 => 0x3a9ea872c01235691da120c5802a099e805937a9a7e5e9f18534089eb3004022a058113c
  | 5, 27 => 0x1082140164491490161d2999aa6130e28c3f6c5159e3e523642c35531645e946a9051944
  | 5, 28 => 0x66820e4a204175cc102ba322eb6a5030a33902d24ee32a41382c3510820625499d1c0465
  | 5, 29 => 0xa7d386a6a2c92db0532a2563e4d6b0094cd5468b47635a68a8d34c14a58f2d26789e9602
  | 5, 30 => 0x9d9280a79ab13aab54a99caa4960a22658a570d44aea9209653e725d541a0cf060152ae0
  | 5, 31 => 0xb340e67e598f0da118485876373104eb23208a98f9581884c11374b05aaea22a021f254
  | 5, 32 => 0x8586c147e20a80a86a210c02c3a532ad5288210c9748b0f94c04b45c184bc2b02a1ab408
  | 5, 33 => 0x505802c025c2e08a8b28a36bf5eaed7002021a9382d5b3388502a61c11ce40d46808f096
  | 5, 34 => 0xea25ac880133ac40d6a83096163123d9a3b6d9099a8d6926ac23a1c0f0848f064341160
  | 5, 35 => 0xb50311821b485ad002b38c16d66881e8d6ddb2d91b068041a8049a1858c10d0013346ae8
  | 5, 36 => 0x11f8bb7017b35667c70b645e5a5329c76a61d8d49b6f16d154cd00aa0edd6db6384b36b
  | 5, 37 => 0x828868186e6cf6ddc91883512eca8eb4d5410c8d308eee221
  | 6, 0 => 0x66a3c9b7e215f4ec89ba906f97b2adeaf202491faf067325deed75ba23d7289530ed2467
  | 6, 1 => 0x3262004e62ae253676ba8582c4d33e230e4d3b61b0abbbf611ccff45e0f0489c0e02fee6
  | 6, 2 => 0xbadfc0435c8b302c9244e431f80469540435c7608ab8d66e33168c04252bc531e629a785
  | 6, 3 => 0x2c99f018b251932e67cb6032b75bce16eb95abe53260832031cc7669a2dcc0869bfef392
  | 6, 4 => 0xceb433867732586a6433e6d9a084d24b3575c53431092cc934c83529990cf7c736618b82
  | 6, 5 => 0x612b1008c126d8684c266343a0cfe44ec87cf0ecc816c714c119669e64109a3218c2c4d
  | 6, 6 => 0xba94edb7bc0b309b77d31912496d293733a4728218a354968c6ac6c03319b93d11930ed0
  | 6, 7 => 0xc35def682c26132b75d56a723a732a48fd826ca790e53cb6735197bee9c1092013319a16
  | 6, 8 => 0xd76b732962adef0586326b2f187d5b342da532021cc4145aed0b824960106d0cc94da68f
  | 6, 9 => 0x6824b60c6c2688ce351a80b5e651ae67214abce49a6351ab9b00922aa4895a6045fc1061
  | 6, 10 => 0x73600a9b304190ed7e2b9d913a64961e7ba62b34c1805012611786d28d4c855cd24b65b1
  | 6, 11 => 0xcc39b25b01a8582da732a688382d085925b4bf820a7af495fb12a1bfa586a64685d52d82
  | 6, 12 => 0x100b4b7b2ade71e8c6810482353315adbb54d0d525792ae94ec6429b9a24e6bdb4d1b78
  | 6, 13 => 0xc16ab6e084a22c1055bab98ed78ca25b4b822a135cd813f6936d793b6ab6db03f6bb4053
  | 6, 14 => 0xc4e9cc892abdd5240273056bd931e6434208c1665a7a5c8858ab80cb95919531ae774baa
  | 6, 15 => 0xb6e40464cee8107892add5cc02ce8f11276d29fb7016baa9842924a54d24022a80ada92
  | 6, 16 => 0xcc60882cdbd6a89bb0326e8ad7cd2ed376cd2699375882aec0ed7c420598a8bbfdf75455
  | 6, 17 => 0x2be0b65992b5d518413b0ec109a3b15404e66c820c8926c8589b900b65dcda5492691276
  | 6, 18 => 0xd623335bdbd249b876c5e64957faf24b7835cc8d48385c613778e601656ae352ab9404e6
  | 6, 19 => 0x7424b33ba4924b0276665db3ad9d56732f78d455c8441c361eae3573398ce16dd1919ad0
  | 6, 20 => 0x44b98ac92d0106dad366e5ef4bb1aadb36672a34374cdbb1549b7c2a2e4ec35c3906a6d0
  | 6, 21 => 0xc4df74e6444df083bc2addccf9705d7811a626ed004bbd2954942149194c84d72ded98c6
  | 6, 22 => 0xb3ff3255733331e5433e65fe0810951e5802aef31b804b6a5259d1e0eb77977365b0016
  | 6, 23 => 0xbb1919bb533a48044cc5608ab7604226f7531a9340a5432a26a78420ea30455d2e3f3591
  | 6, 24 => 0xbc9912587496093467df341a0356785805a4046214c0849340cb53bb957217c735b58a87
  | 6, 25 => 0xb24aff99bc19eee4d25704a892abb4f818e491db4bbf32666a7a03221f256dd80d6aee6
  | 6, 26 => 0x33b19241649665a78d6624aeb7ec997d09ad6685af408d1a6d12840b058c981663f8c9b9
  | 6, 27 => 0x4600b4b80336a02ce6c8ec478b9496102c92e14f76597d841d4cd0011942ccc2ae971fac
  | 6, 28 => 0x3b6b524bb1aeb86a9272e1cec920b5e9ca53cc9591835a9904ecd0c16b6a664bf6833970
  | 6, 29 => 0xd28d52584af67513bf46f0f63aecc9db779229a582d973b1902c64a9e5c2c16b68d46a08
  | 6, 30 => 0x7c0582da5d0a135876dea26da91d5dd41199c04f48389e26a1a0e50163c2dc10b0d5cc35
  | 6, 31 => 0xe2a48ca96d422733a1730588259040d51664b6e5f58d0496f5cc021d5d51257dd05b6ae6
  | 6, 32 => 0x29b3518cd0b660048949473248cb6ed1cc6533dd4c83a016d2ef97cb94ced78c164b0416
  | 6, 33 => 0x3394c2c8b1af08fc84d7248c97ac619340d30b6f2ec16d70d723a441f0b6b53cbd7af435
  | 6, 34 => 0x325e77b81c91542ce50ae642d7533d78768bd99086b825de0095c02ea3f017dc371b6241
  | 6, 35 => 0x20a2ef58bbe8232bb2cde00cf91bade5cc55bb6f5296d4623758b93b5d5b27e208227a02
  | 6, 36 => 0xcb9d8aacd44de5a1b4a9e8cae4d45f22dabbc166d24a62a85b168c43df8117932224c9c7
  | 6, 37 => 0xc06c6e98f2680b01accf8092597c6e38c8a6cae6b3215c16d46ad3c1713137ade8d6a7c2
  | 6, 38 => 0x41946e89448d6fd8b06128a855c2a68ed9b012312595abb99a775c61d82ce645b370492
  | 6, 39 => 0x32f0aafb1dd66f10e6da3999a16dedd46b75be31411a5681902c64338d5998c49249a04d
  | 6, 40 => 0x1340a864c7058058b686d792922c822da53cb823538101192f1982aa6d359733ea73599
  | 6, 41 => 0x717374a832cf30b2cda9b949a3566191cc424deed8c8420f2c0588c1334c9cad36081008
  | 6, 42 => 0x46290a79bc8eb8c855660d6fba7a9a98c84db699268d0c6c18c84acce9b00087fb972692
  | 6, 43 => 0xcce550608ce5d4104dd2a535076d4991128fd254f2dce5300aa7a90b19c2d5e44b32db96
  | 6, 44 => 0xb6e972635cb99327ac32997439702e2874772adef9659d2955fee62988525a52ab342c35
  | 6, 45 => 0x33b4f9092680d5ff8701601cd8abf6b86b901ae051808dde96ae961a9376202043435257
  | 6, 46 => 0x4630cfa0bfa48c9b243e96ee66e115c0582463dabc3b2ab35cdcccbb41a1902a85b0408
  | 6, 47 => 0xcc552a635d1e65ff916860314166980b47b429e1f48ccc0234c8354b12aa6053273d9816
  | 6, 48 => 0x2b230843c2ae2b099bbae80ca8c490d74b97c76c315740b6d5a692ccec113ac299074a89
  | 6, 49 => 0x3b2275a08c06975a16320232ed3685d06b8d26e097381c723cbca6c4b34ad7a0b022f36d
  | 6, 50 => 0xc2eef4621cc9548384c5e97798b681970b751a9db0a53c960b3a890105875a51e65eef9d
  | 6, 51 => 0x2685ada35c05df597d0b226ebac20954cfa326de2f016449d912649e809cc55c126af416
  | 6, 52 => 0xde230cc9bccb359a594494c826446602f04d4d64924552a858aae632e7b8ba7d0ef09448
  | 6, 53 => 0xba61afdac3219c118c211939ba4bd1db4002d505b065532b9918021aa530008c0008c864
  | 6, 54 => 0xc6e5ef016cb5e06aa6cc99edba94926aae35dd1934797cb05b7a160b37ba1ac33eb4c981
  | 6, 55 => 0xbae00c841c29902d5e69a31a6bb
  | 7, 0 => 0xd66b06bb2d6022f3d37374fa9d2bc821cc35c15d3a616e939ba7d2e8955cc35d671f65b2
  | 7, 1 => 0xd65b52492ea6cae808bcf46e9d4ea7446a081add3a616bcf48c8080b6b3a379eb754c816
  | 7, 2 => 0x1a85ae9d1eab4c2dacea6b02db2eb667aa35ba05b5808c11dbadd50b6cbadac2a85af374
  | 7, 3 => 0xe9de7a5d51a8d6e8160b54eda55e8f1ef3820b5d2f2350b6446bd2e9f586a160b5d01016
  | 7, 4 => 0x2ae64ab80c8ecae9c71a85af3d11af56efc7bc8d758163b74af23569ec92579bbde41179
  | 7, 5 => 0x1a8d75816eaf4afd97eb6b2e8e61a858aa16bc85b65d17339ae8161ade411d3bf749cc16
  | 7, 6 => 0xba05ba7ac0b05ba435492482c16e9f53a5740b6b2e9d5e98d46a16eb74b58164954eda02
  | 7, 7 => 0xea75afc163265ee8d3327506b741af446bd4ea8d723acea6642ce60405b8ee6d675aa616
  | 7, 8 => 0x40586b74e8f1fa7d6e89dba582ba75ae9800b747abd5c1747a9ace8f5811c7d90d42c08
  | 7, 9 => 0xe90d6e835ea8d42c16ba02359771add02dd1eaec82d791aeb06bd5d67475979d665f6574
  | 7, 10 => 0x69f53ad7ee3f52f3d31af57a579a9eb0ab74b6eb0aa64bce03657432752e8160b157a7d6
  | 7, 11 => 0xb71f59d4ccf5b2235015df8facba6446a16ba75359770b71da779495d358021ade46b79
  | 7, 12 => 0x3271ef235e9858c892bc8202c35bcf4fa579040d6fdd6cbde4aa16eaecb8f80
  | 8, 0 => 0x405810351a82010080405810161a8d41008040201008
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 8 s ws hint
  | 1 => checkCutEntry dom_13 roots_13 5 s ws hint
  | 2 => checkCutEntry dom_23 roots_23 7 s ws hint
  | 3 => checkCutEntry dom_21 roots_21 5 s ws hint
  | 4 => checkCutEntry dom_15 roots_15 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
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
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_160 : ∀ i, 160 ≤ i → i < 176 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_176 : ∀ i, 176 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 208 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_208 : ∀ i, 208 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_224 : ∀ i, 224 ≤ i → i < 231 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 224 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 231 → Z 4 i = true := (range_split (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split (range_split z4_48 z4_64) (range_split z4_80 z4_96))) (range_split (range_split (range_split z4_112 z4_128) (range_split z4_144 z4_160)) (range_split (range_split z4_176 z4_192) (range_split z4_208 z4_224))))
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
private theorem z5_800 : ∀ i, 800 ≤ i → i < 805 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 800 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 805 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176)))) (range_split (range_split (range_split z5_192 (range_split z5_208 z5_224)) (range_split z5_240 (range_split z5_256 z5_272))) (range_split (range_split z5_288 (range_split z5_304 z5_320)) (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384))))) (range_split (range_split (range_split (range_split z5_400 (range_split z5_416 z5_432)) (range_split z5_448 (range_split z5_464 z5_480))) (range_split (range_split z5_496 (range_split z5_512 z5_528)) (range_split (range_split z5_544 z5_560) (range_split z5_576 z5_592)))) (range_split (range_split (range_split z5_608 (range_split z5_624 z5_640)) (range_split z5_656 (range_split z5_672 z5_688))) (range_split (range_split z5_704 (range_split z5_720 z5_736)) (range_split (range_split z5_752 z5_768) (range_split z5_784 z5_800))))))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 832 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split z6_256 (range_split z6_272 z6_288))) (range_split (range_split z6_304 (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400))))) (range_split (range_split (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 (range_split z6_528 z6_544)) (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)))) (range_split (range_split (range_split z6_624 (range_split z6_640 z6_656)) (range_split z6_672 (range_split z6_688 z6_704))) (range_split (range_split z6_720 (range_split z6_736 z6_752)) (range_split (range_split z6_768 z6_784) (range_split z6_800 z6_816))))))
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
private theorem z7_176 : ∀ i, 176 ≤ i → i < 182 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 176 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 182 → Z 7 i = true := (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 15 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 10 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 10 := S_31.noCircuit

def isoMv_62 : List (Nat × Nat) := [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]
theorem low_62 : Lower dom_62 roots_62 goal_62 10 :=
  lower_iso isoMv_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 6, 7)] (by decide +kernel) (by decide +kernel) low_62

def target (x : Fin 6 → Bool) : Bool := (17361588562930554255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [12, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129836__k11_aux

theorem PEqualNP.Outside.V_meta_129836__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361588562930554255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361588562930554255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129836__k11_aux.upper, PEqualNP.Outside.V_meta_129836__k11_aux.lower⟩
