import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109743__k11_aux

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

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xffcccc0000000000ffcccc0000000000ffcccc0000000000ffcccc0000000000
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffff00ffff0000ff00000000000000ffffff00ffff0000ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffff0f0ffff0000cccc000000000000fffff0f0ffff0000cccc000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffff00ffff0000ffcccc0000000000ffffff00ffff0000ffcccc0000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffff0ffff0000ff00000000000000fffffff0ffff0000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfff0fff0a0a0a0a0cc00cc0000000000fff0fff0a0a0a0a0cc00cc0000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffff0f0ffffa0a0cccc000000000000fffff0f0ffffa0a0cccc000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffff0ffffa0a0ff00000000000000fffffff0ffffa0a0ff00000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffff0ffff0000ffcccc0000000000fffffff0ffff0000ffcccc0000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffff0ffffa0a0ffcccc0000000000fffffff0ffffa0a0ffcccc0000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_58
def pairsG : List (Nat × Nat) := [(10, 42), (18, 50), (24, 56), (26, 58), (34, 42), (34, 50), (40, 42), (40, 56), (48, 50), (48, 56)]
def r1sG : List Nat := [10, 18, 24, 26, 34, 34, 40, 40, 48, 48]
def r2sG : List Nat := [42, 50, 56, 58, 42, 50, 42, 56, 50, 56]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [44127302988330]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0000000141400001414000280028002800280404040404040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc30e3343b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffaeb757b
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_58 == dom_58) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 5 := by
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

theorem low_58 : Lower dom_58 roots_58 goal_58 5 := S_58.noCircuit

namespace S_120
def pairsG : List (Nat × Nat) := [(16, 80), (24, 56), (24, 88), (40, 56), (40, 104), (48, 56), (48, 112), (64, 80), (72, 88), (72, 104), (96, 104), (96, 112)]
def r1sG : List Nat := [16, 24, 24, 40, 40, 48, 48, 64, 72, 72, 96, 96]
def r2sG : List Nat := [80, 56, 88, 56, 104, 56, 112, 80, 88, 104, 104, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [79268594333776]
def xsM : List Nat := roots_120.map (· &&& dom_120)
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xde51cb90
  | 4, 0 => 0x3ba6780b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x10101010000000001010101000000008000800080008000800080008000804040000040400000404000004040002000200000000000200020000000001010101010101010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 121 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7831e067018f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe7a73e9ef63afd5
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_120 == dom_120) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_120 goalM u ys) : RunD dom_120 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_120 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_120 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_120 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_120 roots_120 goal_120 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_120 goal_120 := by
    have h0 : isConstB dom_120 goal_120 = false := by decide +kernel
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

end S_120

theorem low_120 : Lower dom_120 roots_120 goal_120 5 := S_120.noCircuit

namespace S_118
def pairsG : List (Nat × Nat) := [(16, 80), (18, 50), (18, 82), (20, 84), (22, 54), (22, 86), (34, 50), (36, 100), (38, 54), (38, 102), (48, 50), (48, 112), (52, 54), (52, 116), (64, 80), (66, 82), (68, 84), (68, 100), (70, 86), (70, 102), (96, 100), (96, 112), (98, 102), (98, 114)]
def r1sG : List Nat := [16, 18, 18, 20, 22, 22, 34, 36, 38, 38, 48, 48, 52, 52, 64, 66, 68, 68, 70, 70, 96, 96, 98, 98]
def r2sG : List Nat := [80, 50, 82, 84, 54, 86, 50, 100, 54, 102, 50, 112, 54, 116, 80, 82, 84, 100, 86, 102, 100, 112, 102, 114]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [77060947325520, 41877112115250, 77129395097700]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550055000000000055005500000000aa000000aa000000aa000000aa000140014001400140014001400140014220022002200220022002200220022550055005500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 119 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03fc0003c3f0f33b8cc8376ffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa3fd2a5fd7f5f33b8cc9776ffeaad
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_118 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_118 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_118 roots_118 goal_118 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_118 goal_118 := by
    have h0 : isConstB dom_118 goal_118 = false := by decide +kernel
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

end S_118

theorem low_118 : Lower dom_118 roots_118 goal_118 6 := S_118.noCircuit

namespace S_122
def pairsG : List (Nat × Nat) := [(10, 42), (16, 80), (18, 50), (18, 82), (24, 56), (24, 88), (26, 58), (26, 90), (34, 42), (34, 50), (40, 42), (40, 56), (40, 104), (48, 50), (48, 56), (48, 112), (64, 80), (66, 82), (72, 88), (72, 104), (74, 90), (74, 106), (96, 104), (96, 112), (98, 106), (98, 114)]
def r1sG : List Nat := [10, 16, 18, 18, 24, 24, 26, 26, 34, 34, 40, 40, 40, 48, 48, 48, 64, 66, 72, 72, 74, 74, 96, 96, 98, 98]
def r2sG : List Nat := [42, 80, 50, 82, 56, 88, 58, 90, 42, 50, 42, 56, 104, 50, 56, 112, 80, 82, 88, 104, 90, 106, 104, 112, 106, 114]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [44402180895274, 81476207523920, 107865052958770]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb4cff50095745bd489219d1824ac2c94
  | 6, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a000000000a0a0a0b4001400140014001400140014001400000282800002828000028280000282d050505000000000505050500000000a0a00000a0a00000a0a00000a0a00010101010101010101010101010101010028002800280028002800280028002d050505050505050000000000000000
  | 0, 1 => 0x5000500000000000500050000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x438205362705462505432105
  | 6, 0, 0 => 0x436205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc03fc3c1cf1ffc7c07c0ff0000383fb3203cdf0f8c3bff0000
  | 0, 1 => 0x1c00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5c02a97c5df15a05407e8ff55a5fabfb3227cda0e883bff90aa
  | 0, 1 => 0x1685d51
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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
  | 4 => 1
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x7a2fcaa7
  | 5, 0 => 0xfdd9de2f94313c4053eefe433175902130d05350
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x80100
  | 5, 0 => 0x1000000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_58 roots_58 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_122 goal_122 := by
    have h0 : isConstB dom_122 goal_122 = false := by decide +kernel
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

end S_122

theorem low_122 : Lower dom_122 roots_122 goal_122 7 := S_122.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(16, 80), (20, 84), (24, 56), (24, 88), (28, 60), (28, 92), (36, 100), (40, 56), (40, 104), (44, 60), (44, 108), (48, 56), (48, 112), (52, 60), (52, 116), (64, 80), (68, 84), (68, 100), (72, 88), (72, 104), (76, 92), (76, 108), (96, 100), (96, 104), (96, 112)]
def r1sG : List Nat := [16, 20, 24, 24, 28, 28, 36, 40, 40, 44, 44, 48, 48, 52, 52, 64, 68, 68, 72, 72, 76, 76, 96, 96, 96]
def r2sG : List Nat := [80, 84, 56, 88, 60, 92, 100, 56, 104, 60, 108, 56, 112, 60, 116, 80, 84, 100, 88, 104, 92, 108, 100, 104, 112]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [83683887560784, 57365200654392, 83786695463012, 105742973810792, 48500052348984, 79268658570320]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb257fcfa
  | 5, 0 => 0xb01a8540966cf63a965ff8fb883076ed6946ba645075020d3ee094c6
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8880888088808880888088808880888444444440000000044444444000000022002200000000002200220000000001010101010101010101010101010101088880000888800008888000088880004440444000000000444044400000000220022002200220022002200220022011111111111111110000000000000000
  | 0, 1 => 0x1111101011111010111110101111101000000000888888880000000088888888000444400004444000044440000444400000000000000022222222222222220110011001100110011001100110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x6c3105314b05614a05963145634805637105635405
  | 6, 0, 0 => 0x631405
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fb3ff701ff00000f00336672003c1f8019f00780f79ff8000
  | 0, 1 => 0x337e7f1fc01fffe1f0000ffffc3f843
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fb7ff7a9ff51505f287366728afd5fba9bf51785f79ffd56b
  | 0, 1 => 0x177feff0ac015ba8150000552943d043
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
  | 4, 0 => 0xc8c955d7
  | 5, 0 => 0xe4e4511db49fe53cb29681240db77178
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x80100
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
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

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 7 := S_124.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(5, 69), (7, 71), (10, 42), (11, 43), (13, 77), (14, 46), (15, 47), (15, 79), (34, 42), (35, 43), (36, 100), (37, 101), (38, 46), (38, 102), (39, 47), (39, 103), (40, 42), (40, 104), (41, 43), (41, 105), (44, 46), (44, 108), (45, 47), (45, 109), (65, 69), (67, 71), (68, 69), (68, 100), (70, 71), (70, 102), (72, 104), (73, 77), (73, 105), (74, 106), (75, 79), (75, 107), (76, 77), (76, 108), (78, 79), (78, 110), (96, 100), (96, 104), (97, 101), (97, 105), (98, 102), (98, 106), (99, 103), (99, 107)]
def r1sG : List Nat := [5, 7, 10, 11, 13, 14, 15, 15, 34, 35, 36, 37, 38, 38, 39, 39, 40, 40, 41, 41, 44, 44, 45, 45, 65, 67, 68, 68, 70, 70, 72, 73, 73, 74, 75, 75, 76, 76, 78, 78, 96, 96, 97, 97, 98, 98, 99, 99]
def r2sG : List Nat := [69, 71, 42, 43, 77, 46, 47, 79, 42, 43, 100, 101, 46, 102, 47, 103, 42, 104, 43, 105, 46, 108, 47, 109, 69, 71, 69, 100, 71, 102, 104, 77, 105, 106, 79, 107, 77, 108, 79, 110, 100, 104, 101, 105, 102, 106, 103, 107]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [109187923723620, 109045583522408]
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
  | 0, 0 => 0xff0000ffff0000ffc0ff00fc00f03cf0fcf3f0ce3200f3eecc0d83cccadbffffff000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffab68ffff6caaffc0ff53fc55f4bff0fcf3f0ce3255f3eecc5d97cccadbffffffaaac93
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00aa00aa00aa00aa, 68, 69)] (by decide +kernel) (by decide +kernel) low_118

theorem low_125 : Lower dom_125 roots_125 goal_125 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222222222222222222222222222, 68, 69)] (by decide +kernel) (by decide +kernel) low_124

namespace S_126
def pairsG : List (Nat × Nat) := [(10, 42), (14, 46), (16, 80), (18, 50), (18, 82), (20, 84), (22, 54), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 42), (34, 50), (36, 100), (38, 46), (38, 54), (38, 102), (40, 42), (40, 56), (40, 104), (44, 46), (44, 60), (44, 108), (48, 50), (48, 56), (48, 112), (52, 54), (52, 60), (52, 116), (64, 80), (66, 82), (68, 84), (68, 100), (70, 86), (70, 102), (72, 88), (72, 104), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (96, 100), (96, 104), (96, 112), (98, 102), (98, 106), (98, 114)]
def r1sG : List Nat := [10, 14, 16, 18, 18, 20, 22, 22, 24, 24, 26, 26, 28, 28, 30, 30, 34, 34, 36, 38, 38, 38, 40, 40, 40, 44, 44, 44, 48, 48, 48, 52, 52, 52, 64, 66, 68, 68, 70, 70, 72, 72, 74, 74, 76, 76, 78, 78, 96, 96, 96, 98, 98, 98]
def r2sG : List Nat := [42, 46, 80, 50, 82, 84, 54, 86, 56, 88, 58, 90, 60, 92, 62, 94, 42, 50, 100, 46, 54, 102, 42, 56, 104, 46, 60, 108, 50, 56, 112, 54, 60, 116, 80, 82, 84, 100, 86, 102, 88, 104, 90, 106, 92, 108, 94, 110, 100, 104, 112, 102, 106, 114]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [48542596477482, 42116955918436, 85891501013072, 20212757193808, 41911606071346]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 3
  | 6 => 41
  | 7 => 17
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xbf4859276e6ba6874622a272
  | 6, 0 => 0xf6298d17f4708304f161cca3ea44ecbddcf93408da62362dd53f521ec7524398c5920f95b6213bcdabe7c392ab9b8b0da408a560a3bc6cdba154a3a296b8666672eecb3472a292af728df8826b69b9de6aaeda505eb6f9ee5de930955aa48824575783cb5204903b51b857b6442820143c4901e2366df5d92f2285752a39445f27436743244ad02e233de51b1b5ec6e918aac52b1361871f0bd32a630ab072870882b917
  | 7, 0 => 0xfb022fceef1d8f74dd5a9d66caad89949f0900429ea5623e91edaff877c76deb777b356663fab46e635d6ed14900c2cb4121a499407e18383e6da2db34e3af231007ca6d
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142aaaaaaa80000000222222220000000055555050000000005555505000000000aaaa0000aaaa0000aaaa0000aaaa000154015400000000015401540000000002222222222222222222222222222222255555555555555550000000000000000
  | 0, 1 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa000015554000155540001555400015556aaaa828282828282aaaa8282828282855550000555500005555000000000000aaa0aaa000000000aaa0aaa0000000015555555400000001555555540000000282828282aaaaaaaa82828282aaaaaaad5555550000000005555555000000000
  | 0, 2 => 0xaa00aa00aaaaaaaaaa00aa00aaaaaaab5555414155554141555541415555414222222222aaaaaaaa22222222aaaaaaa8000000055555555000000005555555500aa00aa00aa00aa00aa00aa00aa00ab555555415555554155555541555555400000000000000002aaaaaaaaaaaaaaad5555555555555554444444444444444
  | 0, 3 => 0xaaaaaaaaaaaaaaaaaaaaaaaa0000000001540154000000000154015400000000000028280000282800002828000028280000000000000001111111111111111aaaaaaaaaaaa0000aaaaaaaaaaaa000155540000000000015554000000000002aaaaaaaaaaaaaaaaa802a802a802a8000050005000500050005000500050005
  | 0, 4 => 0x155555555540154015555555554015402aaaaaaaaaaaaaaaaaaa80002aaa800055555500555555005555550055555500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x80c704050c218501440c20405
  | 6, 0, 0 => 0x1c604e5006282181380644a5831c162960c740062840c7040644a0c605360c719550062831904c062920c7040644a1c604e6287190380628f1c1380628d0c7040628c1c604062832c704062831c90406
  | 6, 0, 1 => 0x6da1c604064431c6054644a0c218160c7190500628308640060cf1c150062833d904065831c150062960c2040644a0cf1c160c724150062833c740062831c614060c605350062831c160060d71815006
  | 6, 0, 2 => 0x2960c14c062835c6040628318178062961c138062831c174060c2181500628605338062831c654062831c67006
  | 7, 0, 0 => 0xa1c604e019b2831c604072831c605401ca0d91c6040788a0c718101ca0da1c604070031c6054018028308604062a10c718101ca8031c604070112831c605802831c640062831c604e01c02833c704067ca0c718101c02960c70406
  | 7, 0, 1 => 0x2831814c06
  | 8, 0, 0 => 0x2831c60406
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
  | 0, 0 => 0x3fc003f03fc0c0f0f38e3cf0e2fc000000ec000000003fe3c000000000fc003fff0000000fc00000e3332000ef336fffffc00000000
  | 0, 1 => 0x3ffce3ff3ff8fffffc0fff000303c3cff8f3c38800003f000000000000e3ff00003f0003ffff000003fffe38f3fffc00003fffc0000
  | 0, 2 => 0x3fff03f03fffc0f0f3fe3cfffee3fff000effffc0fffc0000fffffc03ffc0fc03f00fff3fffcffff00000fffffffffffffc003bccdb
  | 0, 3 => 0xfffffffffc0003f0003f03f0000fc3c30070c000400003ffc43324fc000ffffffff000003f0000000fffff03f03fc0ff000c7003001c
  | 0, 4 => 0x3fff03ffffff03ffffffc003fff00ff03ffc0ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4bfc04bf27fc0c9f0f38e3cf0e2feaa8b6dfd112eda0a3febe554a91557fd24bfff12aa012fc95503e3332249ef336fffffe4924aab4
  | 0, 1 => 0x6fffcebff7ff8dbaaa00b6d0003b7c3cffafbd7aa4555ff492fffc6eaa8ebff5550ffaaa3ffff554b27d7fe38f3ebdbfaaa3ffff554b
  | 0, 2 => 0x4bfd74bf27fededf5fffebefffee3777249efbbfc0555c0000aab4b403fb40d803f3fffffffffffff000006db6d552fffffedb7feeff
  | 0, 3 => 0xfffffffffffffed00a2d0360048482800050400040000124801100fffffffffffffe40003f4925548fffffdbfb7fede4000c5002001c
  | 0, 4 => 0x3fffa3ffffff4bfffffff6dbfff36ff5fffdbffff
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
  | 5 => 5
  | 6 => 62
  | 7 => 33
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc430845c9393a642738fad834469bf6206064998
  | 6, 0 => 0xfdfd1678fd01cd80fb8c1babf61df846e79e4320e399ed5fe30af11cdf64ab5bd5a02b4fd3864eabce9bf512cc1f0f06cb0d0b5fb9965a73b7ad71a7b7613922b07a5041affe837bae5a0ed7adb1ba19aab263cfaa662b4aa65c3156a419e321a1086b1d9ca732f18d5c9d2288e6c68787a198528107a8558091dd527bbcf7f87962983278a8109f7541fa40740c9a7d721a0e6b6806fd8b67d0031b672c3e1666e4770a47d0e34d4463441e3ae8338a365b9890360f600b321fc6b12f0393302ded25b22cc3c1982c77891328dd5a3c248f65852208855820b6c2f516aba0df14e06d240794ed700466d66f041a9dea0242f6620114de3f
  | 7, 0 => 0xffa47019d37497c9ce630649ce5d6c26c9dcc0d1c4b9451abe7047f6afb03a38a95904f9a6db6515a17fd5a89eb586be9629d1cc8ed503768a8e20287d931250743552236b3ea21160b05f565f44859754c670e047cb630845cf79b544996c483b20f4e12faee1db2ebb9d352cdfff6127880699183a16db17d70c3014e06d24112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1000000040000001d41048000000002
  | 6, 0 => 0x4000a1000004440800000000000000400111020000000c00000020004840000000000000000800000030000000c00061020003840000c41000000000c000a10200018408000e1020031040800000000000000c000a1020000000400000010000000000121000003840000c41000000000c0000001
  | 6, 1 => 0x4840800411000001840800111020000000400000020000000400000020004840000000000020440000000020010440000061000003840800c41020000000c00061020000000c000a1000003840800c410200028408000a1020000000c0081100000000080012102000184000011102
  | 7, 0 => 0x20000000000000020000000400000000000000400000030000000c00000000000000400000020000000000000020000000800000020000000c00000000000000000000020000000800000020000000000000000000000000000000000000c0000002000000000000002000000000000000
  | 7, 1 => 0x2
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 1 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 3 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 30 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 41 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 41 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 17 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 17 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(5, 69), (7, 71), (10, 42), (11, 43), (13, 77), (14, 46), (15, 47), (15, 79), (16, 80), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 84), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 42), (34, 50), (35, 43), (35, 51), (36, 100), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 42), (40, 56), (40, 104), (41, 43), (41, 57), (41, 105), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (48, 50), (48, 56), (48, 112), (49, 51), (49, 57), (49, 113), (52, 54), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (64, 80), (65, 69), (65, 81), (66, 82), (67, 71), (67, 83), (68, 69), (68, 84), (68, 100), (70, 71), (70, 86), (70, 102), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 77), (76, 92), (76, 108), (78, 79), (78, 94), (78, 110), (96, 100), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113), (98, 102), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115)]
def r1sG : List Nat := [5, 7, 10, 11, 13, 14, 15, 15, 16, 17, 18, 18, 19, 19, 20, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 34, 35, 35, 36, 37, 38, 38, 38, 39, 39, 39, 40, 40, 40, 41, 41, 41, 44, 44, 44, 45, 45, 45, 48, 48, 48, 49, 49, 49, 52, 52, 52, 53, 53, 53, 64, 65, 65, 66, 67, 67, 68, 68, 68, 70, 70, 70, 72, 72, 73, 73, 73, 74, 74, 75, 75, 75, 76, 76, 76, 78, 78, 78, 96, 96, 96, 97, 97, 97, 98, 98, 98, 99, 99, 99]
def r2sG : List Nat := [69, 71, 42, 43, 77, 46, 47, 79, 80, 81, 50, 82, 51, 83, 84, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 42, 50, 43, 51, 100, 101, 46, 54, 102, 47, 55, 103, 42, 56, 104, 43, 57, 105, 46, 60, 108, 47, 61, 109, 50, 56, 112, 51, 57, 113, 54, 60, 116, 55, 61, 117, 80, 69, 81, 82, 71, 83, 69, 84, 100, 71, 86, 102, 88, 104, 77, 89, 105, 90, 106, 79, 91, 107, 77, 92, 108, 79, 94, 110, 100, 104, 112, 101, 105, 113, 102, 106, 114, 103, 107, 115]
def mpG : Nat := 0xffffffffffffffffffffffffffff
def pool6G : List Nat := [49646419849770, 109187923723620, 85891413656912, 82597277874257, 58442378652210, 58469053517880, 85990063624292, 82657168478312, 82580095124816, 108951094243920, 48542613320490, 43015361145394, 49612431305272, 108986110332978, 85929934082148, 45506071639594, 85891514713424, 58468047399480, 49612060111402, 85955703361636, 82597277612114, 109045583522408, 108985554647121, 85990064017508, 82657538494533]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 34
  | 6 => 279
  | 7 => 1082
  | 8 => 544
  | 9 => 38
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa4d2c08b886bc771
  | 4, 0 => 0xab1a71a2a7172d155ef7163d53b40ae3374d11c9
  | 5, 0 => 0xfbf85311f667750ae6210956e3a667dbda5d64acd1dd5ee1ba3d7a83a20317159ef8af869ea53f4490ea5b8c8f4991fa878937b5823e462a7c385be17a00605c7234bb706d9fcece6a7282e165009b9e59fbbbfa5447b3404aef1aa9460a3f7c35a10c6c359e46e12afdf8d92af0b8ab247e121c134a50df0dd860950db3317a07b36c1b0385fe47
  | 6, 0 => 0x3b9e6e9f3aacb4163a9a5fdb391c721438f0204f3846918c3826b4e337843ee83701c371362fe84135dbb449331a16a132f92e1c31d54e013114d51631123db730e7c94530d478632f52c38e2ea437fa2aa50ad728be257e28bbb52328b38ac22727bfcb254e990d254b9f6324f37fcf23e5744b21e918402101b84b2066c4361f23ed5e1e09e8df1d17b05c1c8119261930adba192e9e1e17f6bf5a17be7601176d733c16a14516161266161392437d1323fa0a126046480fbb9c320f8157ff0f32bb140bf3b6e00a0a612c09b6e33a055a7d93054d3d6504a0c9660462cfb004573653044f42d7030d70d3028edd85027979fc0229d7b0011b1101008a16a7
  | 6, 1 => 0x7c39685f7bec4d287a180e4a795f38187935cf6378c919cf78101c2b7775e26475e1ed0c74e3b565734e89727313688072e8f40e72d674c57235a2766d4ec5e76d4d492d6b46e04669a616b46911721068e6fd9e6702281166169b51653242af6441a9ab6387ec43635eb2ad61e75fb161ab77bf5fa478a45f3f26a75e3b85405d9535075d4dcd665ce27fdb5c2c415c5bde2c915b769ef55ad503f359ccc88959add937596e9e0558c994f656b97b2e56463aca523d7272521337864fc52d6c4fb4af334f6ca7954f4443e84bed18644a898e7248e7f28048645cc84730e2464730010944d6984c44a914d743ed18cf438f24ff41c13df73fdc1ef93c7b3a78
  | 6, 2 => 0xb3b10e1fb3444b07b267489fb2421984b15e6c71af7516bdaf43f27dade12165ac9832e5ab91da6faa37dad8aa01f204a801e1eca78931fda7632794a54a747ea548bf62a4ecf05ba426e747a257407ca24ca595a1f2d1a3a0d63307a0abbe95a08d50b7a03c5d079f8c6d879f38e7a19efaf81c9e3a1e359b69fad99b2fb6a6963ab99995128e5d94934103941812cf926de44a921c562f91b1e84290fb73dd9097d5eb8f3746c78cdb9e198c2e11388bc66bef8af7b1db87461e75874378418731688c8715869185ee439885e7a30c842e86aa83a131ce8132a3ce80dfc1c5808f7b427f88ca3e7eac98b87d6e3dcd7d00e6827cc484107ca849307c7e62af
  | 6, 3 => 0xe739d7b4e704dad0e6b666d6e6a74f96e5a5e25ce45c1cdce4572bdbe4330caae26780a5e2581076e22d9c04e1d8c2b0e1c36a2ce131eb58e12f25cddfcfd47cdf4548b4de89c24adcec24b4dabadeabd72a4da0d6946bccd68ed7c5d6819797d654d7cbd5331de4d3e523dcd36e6732d2025e84d12d9927d1184709ce544ab5ce29d643cdff7a90cd42f133cc92755ccba8fdabcad52075c9b94259c8b345fbc7299042c665e1dbc65b12bdc53bca66c53ab1d7c3a6bc7fc37c480dc2f20c77c2944a6ac1519f99c07d8e10bf020716bc947bd2bc13a085bb6062e1b96108cfb9441066b8cd2faeb88eaf9bb7e317d5b7b0db5ab4af803ab44cbe70b3bb2b16
  | 6, 4 => 0xff921f10fdb200f5fd277303fd0a39cbf6455256f5eee796f532eb8ef3ca61d7f0d00408f0537092f028e6e3f00f7b8bef9ba077ecf44b76eccd411aea4b25b8ea414ddde9f954b4e9e9e3e7e9232d68e8e6b402e8c83384e7d967e8
  | 7, 0 => 0xe9f10b40e9ae28d0e34febe0e150fb00dabadad0d933ef30d783e9d0d5877940d22d6d20d118f1f0cea597a0cdd0dc10c902a490c8d03de0c703de10c18f2de0bee8e0d0bd989630b9faaee0b6ec2710b4e86960b444dff0b37ca880b3557900b30fd1d0aec1de60ac3c2f00ab1d04f0a8910280a35e04f0a15f3e709b6e33a09944413098f4acd0940c2920935c21c090bc326089a90f10891d3ec085e96e207f0224907bd20480785b03307689f9506e007f305f27b2705e7576d058b0cfc05018f91047e33be045ad592043d53af042f063b03d63cb3024a6857024a5a1a0217f6ea01d9bbc60184448500f942a400bd337000b9ea4b008cadbf007c5079
  | 7, 1 => 0x1ed15e401e499d891e22fe391df8bd821de21e2a1d8a78ed1d573f4e1c1dc2b11c0da5871ae84c021a3cd7d11a39ebfb19edad7f19ca76b319c483bb19bdb68d19a7c30b19011df918b8204618a60c7a189c932e188ddd57179f56e0174d791116d7bf32165248d9162a77ff15e1007b15c9631715b587c9159bd474158e703015809823157a87e4155013721525436f14ec006314e9bf2214415da413fc2c5113cca60e1394c5631385109f12a578e81269369b124b489e11e7b8d411925abc116ea4df11677386115dfe311100ace410c61fff109bab8d107ee145106f59aa1066cc860fd5c8500fd288970fc78a690fb2c18e0f7d20cc0f4c529b0f03be34
  | 7, 2 => 0x2ca68d6a2c8965cb2c2992942c09cb8b2bf013192bdcebf62bd42ac92bba257a2b895bc02b844be72afb0ad02adb17f52ab129b72a9b74072a84f4352a7bf7e32a6230c02a1133ed29ffda8d29e3487529c92c4f299da084292a01ed29115f04290b1ed129018c1128e7344628c747de28c575b7289c02ca289062e12856dfbd285562fc2845980a282aaa3b280700db27daf61927c49a3a274327e326f794152634f4c4260a9f7f26041914250a1375246cacb823daaaca23cacec823a0fb17237db971230f3d0b22c0e182229ba9a22239875a22272db3218f833b218f6678218c85c32175bda52169b05720ae55402015e991200418631fb8a6361f9e8a10
  | 7, 3 => 0x3c0990d83bb7bdcc3ba5b52b3b3596cf3afaf7193a00fd5e39bab40c39ab11f43985848b39732b50395d73d23943548b3918e019390fcfdc388cd0873846089138087fa737c37a0f37bc79633779adc1373f049536c2c61036b585e2365c1b033633f712362fe84135fecd0835d323af35d1a1ce353188ad3515555734dbcbf634a3be49347ab70e343f2e5733f2544533ac8e1533abf1fe33a2557d3315346132c67f7432c545dc328181fc327dfa0532415da93203985531fd01b231b3a37731980a4b31400f67311d507830fdd95130fc9c9530e7574830c1874830bcf9422f6d5e252f48603c2f3605002eea13e72ec3067e2ea2529b2d13142b2cc663a7
  | 7, 4 => 0x4c30b8a94c1e2fa34bc468224b526d134aa167104a9762b84a8353714a43093d49dc731d498c6bec497461a64966a7df496638ed494dc8ea493bd0c7491384b74906e4ac48529733484b38dc48471d1647e3e39a47db55e447d4fca9479248a7471a17ac46eb99b446dbfe3246b854d24666328c46343317458999a045553f88451c38c1445e0ad843bd80ee43929960438943f44371731e436df6ca434e2aa44343825842f05de9428bfec141eaaf0b417fc0944058f17e40241fef3ffb2f713f8ec7693f84e48c3f66c3a93f62849b3f3c05a03eecbc8d3ecaee313daa5a6a3d96ae563d8a41553d87d9ec3d6d90453d2766423cdabede3c6f7c3c3c2e3a94
  | 7, 5 => 0x5b2f385c5b21f82e5b0e71645ac2c6eb5aaa0b085a9addfb5a4a373959e6eac659b96e7759b18585593190ac59131a6059091d725814b27557994cfc572108ca56e7dcee5648d1e255e716105595cf54556ef3b35566d9d9554a7fa655451b4a55200b345462dc16545a9bac53fe502253bbbcd25392541d537e13f952f4068052f0824e52b6f6fa52ab43455283bea7521ad36151f3d5ae51c3b81451bceae6515c6a3650e3cf25509bc78750703bbc50495e42503e71c64fdab0ff4f69438b4f403a1f4e4888c44e0ac3704deb255e4de81f684daf738d4d8011e64d745a754d32f97f4d1c75f24c958f244c905d3b4c8d97b04c83a5fa4c5619084c37c672
  | 7, 6 => 0x6782860067724d87676039bb6747949566fc8cd366e94840669225b2666ff89a666162a1662f188b662ab7876622f0a965fb578f65cb6ba3650c761a650c177964f7c56f643aed9763f73ea163d7187c63a10d9563686534630a18df62fb8ae562fa3f2962f2ad8e62e09b4262b1cd7f623f3de06204a61d61eb1f0e61d0533a618ded46615fa629612363dc60a1e6155fa1511e5f9428445f4c0a025f20f9c75ef789045e8b0b645e84028c5e119fcd5e02822a5dfdb6885de5ef405dc782455d9a97c35d7c42285d378f395d36b9835d1cf2565cbea6015c6f06355c13b8715bf9ce315bf0a7515bde2c915bb8ca865bb5aa935ba7b3515b427a685b3c467f
  | 7, 7 => 0x7982b673796b56f879368b1578fb8b3078f9493378cf450c78ba07ce78756459786ac26e780b4f0077a161877749a58377376a2277110cfe76ffc54b76178cb07612d55775bb765a7596029f7570a549754e146e74cdec9b7481677e746eb0957447234b743ee0ce743d0d7a73a42e1672cff3df72cd55e7721be5d970d40c7e70cca952709b34bc708f8134708c04e0703d20ac6f25326b6eefc5bd6e93a4626e81ef256e6c0d696e62309d6d71e4736cf2899a6ceafa406ca2f2a26c27a52b6c0e6cfc6bb1d24d6b57f8976b34f9f16b04a4196af45aa56a7d65576a40920269fd81c769d17f0b6983752668f9e0c368619d0b68255abe67dfa94067a3dcf7
  | 7, 8 => 0x88eb7e15884a06e7883da61f880cee8687930151875bae1686e9adc286d2dcde8647bd1d859514ce857f463f848fffeb848f9194847892e4845e76be83fff40483bc0cd483779b3f836bd5b083631c428334e44f828287ca82688dbc8207ae6d81e5b6b781c5efae81a4018581904eec816321768138274680b0623380945194802f8b5e7ffcc4f07fb6c9d67eff461e7ed4929a7ea358697e931dec7e8a63617e89b94e7e836c017e5bbcb07e3a8bc17e1303e07e01dd267e01bc2d7dea627d7d5c7fdc7d1b6d1a7cff4c067c5e48357c0960437c09507f7bf4613e7b32b7c17b205a2c7b08434f7ae3bfd57ac3f8cc7a8e580a7a18cae879c76d9279956c5b
  | 7, 9 => 0x991dcefd98a11a6e98935c5e987606ad984822e49846992d981f8bc4981dae7297cdb1f897c0d07d975d65059757d6ef97486225973910e497202e20971b8fdd97014a5796c3850396aa63b196958325966c1a7096673857965f42d8960312b095c260f5959d0096958a33a0957fab21957282139546dfa194c1eb0d93e5cbe99329b4689318381992ee617192e10834922a93cf921a007291e919b991d10b0191462c02910866ae90fc68cc9094177790911c0a901e67d38fe80ac78f89be728f7116658f156fc48e0d92d98dc931fe8d5449188d2c73ce8cf58be18c1c911a8bbaf12b8b6612fc8ad8f92289f3052f89d827e989ccbaf589b5f81089517772
  | 7, 10 => 0xa8988ae6a85d9abca8472532a7b04a97a79f75eda71f4004a7020d1da6eefa16a68e99e8a610798ba6058265a5ecd2b1a5eb437ea5560739a5317235a52e01a8a500c3e0a4c49112a421071aa3fbf24ea3d1e73ea36f6966a3307e98a30fcab5a2ccd645a2a366f8a26a4718a1f52c42a1f04adca1d49452a1aaaf8fa1808c45a0d77cdba0c97d86a08012299f727f629f7181e09f5f6e149edb3ba09e1e2fe69e0341399dd8ccc79d977a079d3bb7589d0f26c79d0baa739cc457d79caf28c39c9822559c2e87b69c0dd3d39b92527f9b875ffd9b680f909afabf3e9a8db0ae9a7e95639a79d5be9a552cae9a3e72399a1a2efb995eda82995b945199229835
  | 7, 11 => 0xb5b29e4eb5a3bbd3b55bb435b54488cab530286ab51d1ea2b50cda0bb50ca888b48a66c7b430c5d5b3bb2b16b30c7f63b2f51ad8b2e2f42eb2c32d25b2b322e4b28d8c63b21ad128b20a6775b1f4b964b1c98c10b16a8b51b15d032fb123c7cdb0eb5c7fb0de1c51b0b93c27afe89d7eafa095e0af24759caf104157aefef9a4aee8334fae41a896ae31beeaadeaa89dadcaebecad8b5bf0ad7b7eb6ad3007c6ace5c93aac9d4b7eac82173dac65e7a8ac5bd2c7ac523555ac366f69abbef497aba17a17ab74cbc3ab3111f6ab2d95a3ab22fdfcab1fca43aa9420a4aa1d5a1caa0a9491a9f54c86a9e9659da9dc256fa8fcb6fca8ddedc8a8b851efa8a11807
  | 7, 12 => 0xc5a24412c56630fac5464492c52bd675c4f5ac40c4d5dc71c4c494bec4bf7d0ac47e3942c4243e39c3ec82f8c39b3570c37fb222c36abd8dc3246cf4c301508cc2dee86bc2d18c7bc2ad4645c227ec9fc1ff50b4c1dcdf04c17e92afc15d3254c14190a0c11b9b0fc0d6131ac0c99b53c0c5b77bc047c27ec0026716bffe1095bfdf6843bfbebc3bbf7ad17dbe3316a8be14056cbd440736bd166e26bcb49530bc8a20bebc6f32aebbfa41b6bbc864ccbb878fc6bb3418a8bb08f23ebac357bebaa00935ba99dcc8ba4748c1ba0d184db9f711bab9ef2732b9375b9fb8cb82f2b80069d2b7fe05cdb7b5fe2fb78a7264b6d0dfbbb6925245b5e996d6b5b6ba14
  | 7, 13 => 0xd42dbc0fd40d082cd3e51f19d3e17c61d39f0defd335e58fd3332004d323907bd27dc9bcd240b5b8d2306997d15e44fed15ac8aad10c8ecdd04e8caed045cd86d0298d22cfcce651cfcca3fbcfc95142cf8f7048cf765337cf03fb04cf007eb0cef2af38ce94b77ece522e14ce26e691cdc1954ecd7b9949cd71b66ccd2dcdf1cd2b12f3cd19a312ccd81d9dcc669e25cbaf31f0cb84bd7ecb37e1d1cb214f4fcb176c72cb0a567acb03894cc9e265edc9da876dc992870bc945605bc9363893c8c84686c8a88f48c88d7966c8897a0ac853277dc811f812c7f0b856c7e7b523c7c61fb2c7b5b871c7383d11c730266bc6f2a4f0c67ed741c64ed787c61b2b47
  | 7, 14 => 0xe1a88eb2e182e072e10faff6e0dd078ce0a04c60e0951d45e08e32fbe02fe6a6df75648adf4e44b8df32c877df0681a5dec6529adebf546adeb3bb0dde8a0d08de50faa1de500d11de2b43a6de096a95dd455094dd2d0bffdd17d239dceb623fdcc11cffdc40dd8fdc203b73dc198727dbb721d9dae8fa02dad2c205daa84752da0b0183d9ec8cf9d9a9e3e8d9932663d969bdaed8b711f5d8b3a6c1d8702551d8211faad80e85afd7fe70a0d7cfe505d7b888aed7b0b789d79f6fd6d791f789d766be85d7626a25d73642d7d71f4599d69cffafd675aa21d63f6913d615db57d6159a45d6037abbd5fe0f03d5cab487d517a3b0d49d8724d4550fcad43b4710
  | 7, 15 => 0xf4216b0bf40fc289f3c522d2f3baf121f3b7e2a4f3619473f33664ddf2c0dff5f2967310f2467e6df1ee5b8bf1e5d68df1e4141cf1c9f7f6f1b5788ff12f6228f0d8de5af0d5e2a6f0c425b5f0a4b23ff06eead0ef6f7f02ef450a90ee20d672edb5ee6dedb54efbedb1d2a7edae57cdecc85af6ecc76811eca9b022ebfa5a3aeb7e8518eb477ce2eb22e140eaf44f31ead19e9beab89a10ea7fb8f7e9d2a346e9c8c069e8df48b8e8a59ddce8975068e8321083e7d97a98e72f4d8be7151fd0e65869afe6503b9ae603d098e5e99108e5d3c32de592816be5661d35e485ba91e435a3c2e3b08f7ce3abda58e3873068e3375186e2a2270fe1e899f6e1db59c8
  | 7, 16 => 0xffefecafffb4eccaffa3360eff8e5b83fee120e7fe9988d5fe8323fafe32c0e0fdff98affd59d46cfcdc979dfcce3241fc821ce0fc6a6169fc67ec09fc5978d2fc4f027dfc10bd4efbfdd0defbd5bd69fbc92630fba767a1fb5e3d05fb44f4a7fb160008fb0084e5fa824da3fa67cb89fa06cc4ff9fb3edcf9f4b883f9b12052f98415fcf9807218f944ca77f8e643b8f8e60afef8d54773f8b68fc1f8718d19f85763bff7af1987f7ae3510f7a0f4e2f7716ffdf73aca35f7215584f6ea807df6620b80f6122c9ef5ef30d3f5a78820f590aed7f4f981c9f4f61812f4dc82a0f4c72f4ef48dc47d
  | 8, 0 => 0x261184d22603f20d25cf8ed225b8ea7e25050bbd24582c8423d4433c211ed87820d7c66920d44a152073dbac1eb998df1d29cf891cf51ab41ceb37d71a80a4a91a69146e198c7073190c087619056fde1783eafc175364fb16a9a7d6168f19c11634e8be14e4c63814a557e0144d75e413e03d4013b0aa69137eadc713525e1412afea601297dbf812034bf411d6327b10cf47f71081f41a100673930ff72b020f6354fd0f4b63b70edacd9f0ea2ab780d4b7f020c7be21b0c5d09e50c3965cf0b0609310a1fa6d609362f25090539cd07778738072f7f9a0703f3cf039fa6b502c61e3b02b1e7b6020738450163536b015fae6701203cb500e40cbc00672439
  | 8, 1 => 0x40cb005240bb73744005044c3f2f8ff33ea9d6383e70b6583c72e43a3c47a3c83c44578e3b6409d33b20111c3ac0c3fa39a40a08394fb8b4392c4c5d3842a06a382406ff379bce5137933a55367039433570ed58351f4ba534a6bbf3348ca9593415ef4933af252d3380ffa732b0d2f13271372f326090e2322fe9df316461b03158e5f73122101d30f8a7682fff0f0b2fed1c872eeb9d9e2ecb0af82eb4e17b2e8161812da4c5112d9095e52d8ab2772d137bb42ca68d6a2c6d94d32c54b4db2c07c3d52b1fd4852ae1f8ba2a6571862a56ef152a23fcd82a134ad929cf964b298482ee28e43b1e28d33cda286ba29d27e9a6bc27dc96a02739bf7126bb1858
  | 8, 2 => 0x5ccd19515c2d37a15c09abb45be9bf4c5b79572b5b680f785b5f44915b104e755b0a368f5b0107145a659f515a5db14f5a3189ca595bcad858afec95582b812f56fbbfa6555817c954faa4b654c402305464510053e616ec53580fea52f4ce4052c743405259d3f651b693ab5193eedc5184b1504fd860234ef8d9b44eaf31d84d2c78994c5619084bda97b44bc883e84bb054c54b9cd3284b7de2204a91f7fa4974c04748c49ed048be4be248812873479eb2bf4763d5124747e7a84729fcca46a7880d462e36a1462a81b745c7f056458bae09454ab35b450a304244a1f912438943f44340ea8c431145a44299077f4210a9cf416b83fa41533fe14129e34b
  | 8, 3 => 0x7761408c77180559763302ef75f5044775ae762f74a1af3c741e585273ff13d173effae773e2a59b73d65445739aba4d71219ea5709007b3702538916ffb47d66fed42076e9f6f316deb298d6ddf9bf86ddf391b6d7021b16d4e497e6ccba2d86b6945db6ab65cf36aad1ab569a020e96990f250692341af6921447667fe436466a00faf6633c4bb65c297b665a3f96a6589e6d065386bc5645a3edd641f140363457f7262fb68196256236e6252acaa623d59bb61c4ca0961aab76f61437d3a60de9ed75fe8db155fdbcaf95f4c0a025f2c42f95ef6a2375ed814615ec0a0d45e76f40d5e46c38d5e10b92b5dd3a1255d5a6afc5d220a4f5cf92bd15cd9d496
  | 8, 4 => 0x9016997d90063eec8fd5b8278f76f72b8ebcff4e8e53f6198e51afca8e446f9c8e2a5d028d0962348cf9d90f8ca08ee28c9532ee8bf9ac1f8bf8ef468b313f378af699a08a59084f88895147887fc317873a781286f6d09986b12f5d86ae6631869920c38679d8ee863e8dca8612f9bc85d3cf8784554d61841082cd8379858d836bd5b082912c5381825f16817a4a49815e91d78108163e8096d1e380761e00805cdfa1802e66107f4e6f717ee6df907e439ce07e29b6107dc3de7e7dbe67387caee35a7c9d6db97bf5a68f7be224367b6994847b4f81ea7b36ec387afdcd527a4a86af7a2aab2279fe75a079dacc4078bbf1df78668a1477f911f877808246
  | 8, 5 => 0xae0204a9adb40031acf5c393ac857047ac590283ac1e029eabdc3790aba938e9aba72f48ab8d39dcaaab0016aa2928b5a990779ba89c5e09a8836763a86d7689a7699ab9a7451c10a6ca2c42a69ea38aa693bdeea6132c8fa5efcd55a53e5d47a41dbc29a3a5a005a35d48d6a2dc573ea2b5914ca23a47c4a22ad984a2123d2ba1817081a1227608a0580e3aa01ea3699fdffdca9e80c2f39d74f3089d5b548d9d4346a79c8471599c702a6a9c35912b9a1ae87b99f35381999d40fd98ede3119856c76d97a08bf0977ecc11975d6505971b78fa96bfd52d9631d63d961097e3946db52f943c37c093ef512a936e5d7d924c0e4492251e76913ca0a8909eb996
  | 8, 6 => 0xd134612bd05e2ec6cfe6cf45cf7e006acf56029bcf304b41cee4c0d7cdfdc547cd1d64afcb9ed109caa8a944ca5fb61ac9c2ec3ac8e4d863c8056c20c74fc98cc61b6dcdc610d8dfc57e8c6bc5535e2bc4c3a943c42f1e97c3b68ee5c39c7c4bc397ce49c2938dd3c2797b39c1c7c6d9c0acaabbc01f313fbf6fd654bf45b7d7be9151c1bdfb7090bceb6dddbcd86f7ebca76cc7bc61b383bc25a7b5bc234ea6bb004d94baf6b536ba7e2584b9797ea2b8a6039ab7f3667ab6ec6992b6e81122b5c96880b574d8fab4c678f3b48598e4b41962a2b3a73663b38bd90ab36f1e86b3294770b2f97e81b2eae545b2de2e72b270e6dfb1835a13aea6f46eae97cbca
  | 8, 7 => 0xefd70c9eefac982cef463ff4eeeb9debedc89cd9ec489f2bebedfa60eb9a0147eb6e52dfe9f35729e8d515bce8975068e86b9dcae8083267e7489cb8e6c9add1e6b6c017e60659a2e5b3348ae591dc4ae5439b84e4fa4eb6e4ee52bee4ec037ee3db6be9e267e2dce25122e0e15a8946e144e1cae1063b85dffc3c88dff6d8e6df80c0bcdf7e4a35df632782df333469df3041e7deea97d0ded08536de8fe568dd2676c2dc3c4b8bdbfc84aadb9cc1d4db6181a4db194a79da67937eda117184d9b0c9aad980a4dad92f797bd90dbaecd909a4cbd8bf007fd8233b4ed76b586dd7575791d744e4e4d64c5e49d6324223d60cd6cfd4f48d21d303e22ad220727d
  | 8, 8 => 0xff8781e4ff350b83fea82cddfe1aa226fe120a71fd95197efd04dd5bfcfd74c7fbd7cab9fbb7c077fbaff0d4fb615ed6fac7f7bafa615c89fa3b72c5f98415fcf9652d57f8213c27f81e769cf7e6fda7f7705476f5d284e5f4eb2b32f4e5aef1f4d26aa8f43e127df3efffe7f3af6996f2d80fa1f2301733f1551f9cf0e506c5
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fe0183b01dec9a6b6ddcd7784d54d50f2cd3d5fe9c9544dabc56e85b2c2f82f95b777c4cfb398956ead4d2290aa83b7fa904481bd867a875885e9baae7f7890767be7163e4d8b8bdc4328eb013d421e4436c21e2331caa44b30be63352efa42272a92cbe419d93785158a5a4a1467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff0fff0f0f0f0f0ff00ff0000000000cccccccc00000000cccccccc00000000ffffffffffffffff0000000000000000ffff0000ffff0000ffff0000ffff0000fff0fff0a0a0a0a0ff00ff0000000000fffff0f0ffffa0a0ffff0000ffff0000ff00ff0000000000ff00ff0000000000ffffffffffffffffcccccccc00000000
  | 0, 1 => 0xccccccccccccccccccccccccccccccccffffffffaaaaaaaa0000000000000000ffffffff00000000ffffffff00000000f0f0f0f0a0a0a0a00000000000000000fffffff0fffff0f0ff00ff0000000000ffffffff00000000cccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaa
  | 0, 2 => 0xfffff0f0ffffa0a0fffff0f0ffffa0a0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a00000ffff0000ffff0000ffff0000ffffffffffffffffffffccccccccccccccccf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0f0f0f0f0f0f0f0f00000000000000000ffff0000ffff0000ffff000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 3 => 0xfffff0f0fffff0f00000000000000000fff0fff0f0f0f0f0fff0fff0f0f0f0f0ffffffffffffffffff00ff0000000000ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffff0000ffffff00ffff0000cccccccccccccccccccccccc0000000000ff00ffffffffff00ff00ffffffffffffff000000000000ffff000000000000
  | 0, 4 => 0xfffff0f0aaaaa0a0fffff0f0aaaaa0a000ff00ff00ff00ff00ff00ff00ff00fff0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0ffffffffffffaaaa0000000000000000cccccccccc00cc00cccccccccc00cc00ffffffffaaaaaaaacccccccc00000000fff0fff0a0a0a0a0fff0fff0a0a0a0a0ffffffffaaaaaaaacccccccc88888888
  | 0, 5 => 0xffff0000ffff0000cccc0000cccc000000000000555555553333333377777777ff00ff00aaaaaaaaff00ff00aaaaaaaa00000000ffffffff00000000ffffffffffffaaaaffffaaaaffffaaaaffffaaaafffff0f0fffff0f0ffff0000ffff00000000000000000000fffffffffffffffff0f0f0f0a0a0a0a0e0e0e0e0a0a0a0a0
  | 0, 6 => 0x33333333333333333333333333333333ff00ff00ff00aa00ff00ff00ff00aa00ffff0000aaaa0000ffff0000aaaa0000ffffffffffff0000ffffffffffff0000ffffffff00000000ff00ff0000000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaaff00ff00aa00aa00ff00ff00aa00aa000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 7 => 0xa0f0a0f0a0a0a0a0a0f0a0f0a0a0a0a000ff00ff0000000000ff00ff00000000ffffffffffffffffffff0000ffff0000ffffffffffffffffffffffff00000000ff00ff00ff00ff00ff00ff00aa00aa0033333333222222223333333322222222ff00ff0000ff00ffff00ff0000ff00fffffff0f0fffff0f0fffff0f0fffff0f0
  | 0, 8 => 0xf0f0f0f0a0a0a0a0ffffffffaaaaaaaa00000f0f00000f0f0000ffff0000ffffffff0000ffff00000000ffff0000ffff00000000555555550000000055555555ffff0000ffff0000ffcc0000ffcc0000ff00ff00ff00ff00cc00cc00cc00cc00cccccccc88888888cccccccc88888888ccccccccffffffffccccccccffffffff
  | 0, 9 => 0xffffff0000000000ffffff0000000000cccccccc55555555cccccccc55555555ff00ff00ffffffffff00ff00fffffffff0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ffffffff000000000000000000000000ff00ff00ff000000ff00ff00ff000000fff0f0f0ffa0a0a0fff0f0f0ffa0a0a000ff00ffaaaaaaaa00ff00ffaaaaaaaa
  | 0, 10 => 0xffccccccffccccccffccccccffccccccfffff0f0aaaaa0a0ffff0000aaaa00000000f0f00000a0a00000f0f00000a0a0fff0f0f0aaa0a0a0fff0f0f0aaa0a0a000000f0f00005f5f00000f0f00005f5f33333333000000003333333300000000fffffff0fffff0f00000000000000000ff00ff00cc00cc00ff00ff00cc00cc00
  | 0, 11 => 0x33333333ffffffffcccccccccccc8888cccccccccccc8888ffff0000ffff0000ffff0000aaaa0000ffffffffffffaaaacccccccccccc8888ffffffff00000000ffffcccc0000000000000000000000003333333333333333fff0fff0fff0f0f0ff00ff00ff000000ffffffffffffffffcccccccc88888888
  | 0, 12 => 0xfffff0f0a0a0a0a0fffff0f0a0a0a0a000ff00ff55ff55ff00ff00ff55ff55fffff0fff0f0f0f0f0ff00ff00f000f000ffffff00ffffff00ffffff00ffffff00ffccccccff000000ffccccccff000000ffffffffffffaaaaffffffffffffaaaaffffeeeeffffaaaacccccccc00000000ccccccccddddddddccccccccdddddddd
  | 0, 13 => 0xf000f0f0f0f0f00ff00ffffffffffffffffffaaaaaaaaffff0000aaaa0000ffff0000ffff00000000000000000000fff0fff0f0f0f0f00000000000000000ffffffffffff0000cccccccccccc0000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffff00000000ffffffff00000000ffffffff0000ffff0000ffff0000cccc0000
  | 0, 14 => 0xff00ff00ff00ff0000ff00ff00ff00ffffffffff00000000ffff000000000000ffffffffffffffffffff000000000000ff00ff0055555555ff00ff0055555555ff000000ff000000ff000000ff000000ffffff00ffffff00cccccc00cccccc00ffffffffff00ff00cccccccccc00cc00ffffffffffffaaaaffffffff00000000
  | 0, 15 => 0xa0a0f0f0a0a0a0a0a0a0f0f0a0a0a0a0ff00ff00ee00ee00ff00ff00ee00ee00ff00ff00ff55ff55ff00ff00ff55ff55ff00ff00ff00ff00ff00cc00ff00cc00fffff0f0f0f0f0f0ffff000000000000ffffffff00000000ffccffcc0000000000000000ffffffff33333333ffffffffffffffff00000000ffcccccc00000000
  | 1, 0 => 0xffffffffaaaaaaaaeeeeeeeeaaaaaaaaff00ff00ff00ff00ff00ff0000000000ffffffff0000000000000000ffffffffffffaaaaffffaaaa0000000000000000f0f0f0f0f0f0f0f0333333333333333300ff00ff00aa00aa00ff00ff00aa00aaffffffffff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00ff00cc00cc00
  | 1, 1 => 0xf0f0f0f0a0a0a0a0c0c0c0c08080808000000f0f55555f5f00000f0f55555f5f00005555000055550000555500005555ffffffffffffaaaaffff0000ffff0000ffffff00ffff0000ff00ff0000000000ff0000ffff0000ffff0000ffff0000ffcccccccccccc0000cccccccccccc0000ffffffffaaaaaaaaaaaaaaaaaaaaaaaa
  | 1, 2 => 0xffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000fffffafaaaaaaaaafffffafaaaaaaaaaf0f0f0f0f0f0f0f0ffffffffffffffff000f0f0f000f0f0f000f0f0f000f0f0f00000f0f00000f0f00000f0f00000f0ffffffff0fffffff00000000000000000ffccffcc00000000ffccffcc00000000
  | 1, 3 => 0xffffffffffffffffccccccccffffffffccccccccffffccccccccccccffffcccccccccc00cccccc00cccccc00cccccc00ccccccccccccccccccccccccffffffffffffaaaaaaaaaaaaffffaaaaaaaaaaaa33333333333300003333333333330000ff00ff00fa00fa00ff00ff00fa00fa00aaaaaaaaafafafafaaaaaaaaafafafaf
  | 1, 4 => 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffaaffffaaaaffffffaaffffaaaaffffaaaaffffaaaaeeeeaaaaeeeeaaaaffffffffccccccccffffffffcccccccc0000000000000000ccccccccccccccccffff0000ffff5555ffff0000ffff5555ffffffaaffffffaaffffffaaffffffaaff00aa00ff00aa00ff00aa00ff00aa00
  | 1, 5 => 0xf0f0f0f0f0f0f0f0f000f000f000f0000000f0f00000f0f00000f0f00000f0f0f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f00000ffffaaaaffffaaaaaaaaaaaaaaaaaaaafffff0f0f0f0f0f0fffff0f0f0f0f0f0bbbbbbbbaaaaaaaabbbbbbbbaaaaaaaa
  | 1, 6 => 0xfffffff0fffff0f0fffffff0fffff0f0ffffffffccccccccccccccccccccccccffccffccff00ff00cccccccc00000000ffffffff00000000ffffff0000000000ffffffffaaaaaaaaffaaffaaaaaaaaaaccccccccc0c0c0c0ccccccccc0c0c0c0ffaaaaaaffaaaaaaffaaaaaaffaaaaaa0f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 1, 7 => 0xffffccccffffccccccccccccccccccccaaaaaaaaaaaaaaaafffffffffffffffffffff0f000000000fffff0f000000000ffffff00ffffff00ff00ff00ff00ff00ffccffccffccffccccccccccccccccccffffccccffffccccffffccccffffccccfff0fff000000000fff0fff000000000aaaaaaaaaaaaaaaaffffffffaaaaaaaa
  | 1, 8 => 0xaaffaaffaaaaaaaaaaffaaffaaaaaaaaffffffffffffaaaaffffffffaaaaaaaaffffffffffff0000ffffffff00000000ffffffffffffffffffffffffccccccccffffffffffffffffffffccccffffcccc000000000000000000ff00ff00ff00fffffffffff0f0f0f0ccccccccc0c0c0c00f0f0f0f0f0f0f0f0f0f00000f0f0000
  | 1, 9 => 0xfffff0f0fffff0f0ff00f000ff00f000ff00ff00ff00ffffff00ff00ff00ffff0f0f0f0f0f0f0f0f0000000000000000f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffffcccc00000000cccccccc0000000000333333003333330033333300333333000000000000ffff00000000ffffffffffffffffffff0000ffff0000ffff0000
  | 1, 10 => 0xf0f0f0f0f0f0f0f0f000f00000000000ccccccccccffccffccccccccccffccffff00ff00f000f000ff00ff00f000f000ffffffaaaaaaaaaaffffffaaaaaaaaaaffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000fff0f0f0fff0f0f0ff000000ff000000aaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 1, 11 => 0xf0f0f0f0f0f00000f0f0f0f0f0ffffffff0fffffff0ff00ff00ff00ff00ffffffffffaaffaaffffffffffaaffaaf0f0f0f0f0f0f0f0f0f0f0f000000000ccccffffccccffffccccccccccccccccfffffff000000000fffffff000000000ccffccffccffccffccccccccccccccccffffccccffff0000cccccccc00000000
  | 1, 12 => 0xfffff0f0fffff0f0ccccc0c0ccccc0c0ffffaaaaf0f0a0a0ffffaaaaf0f0a0a00000ffff0000aaaa0000ffff0000aaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaffffffffeeeeeeeeffffffffeeeeeeeeaaaaafafaaaaafafaaaaafafaaaaafaf333333003333330033333300333333000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c
  | 1, 13 => 0xccccccffccccccffccccccffccccccff000000000000000000000000ffffffffffffff0000000000ff00ff0000000000f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0fffffffff0f0f0f0fffffffffffff0f0000000000000000000000000000055550000000000005555ffeeffeeaaaaaaaaffeeffeeaaaaaaaa
  | 1, 14 => 0xfffafffaaaaaaaaafffafffaaaaaaaaaf0f0f0f0f0f0f0f0c0c0c0c000000000ffffaaaaffffaaaacccc8888cccc8888aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbfffffff0fffffff0fffffff0fffffff0ff00f000ff00f000ff00f000ff00f0000f0f0f0f0f0f0f0f0f000f000f000f00aaaaaaaaaaaaaaaaaaaaffffaaaaffff
  | 1, 15 => 0xaaffaaaaaaffaaaaaaffaaaaaaffaaaa0033003300330033333333333333333300ff00ff00cc00cc00ff00ff00cc00ccffffffffffffaaaaffffaaaaffffaaaaffcccccc00000000ffcccccc0000000000003333000033333333333333333333ffffffffaaaaaaaaff00ff00aa00aa00ccccccc0ccccccc0ccccccc0ccccccc0
  | 2, 0 => 0xfff0aaa0fff0aaa0fff0aaa0fff0aaa0ccccccccccccc0c0ccccccccccccc0c0f0f0f0f0fffff0f0f0f0f0f0fffff0f0ffccffccffccffccffccffccffccffccf0f0f0f0f0f0f0f0fffff0f0fffff0f0aaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffcccccc00cccc0000cccccc00cccc0000
  | 2, 1 => 0x3333333300000000ff00ff00ff00f000ff00ff00ff00f000ff00ff00ffffffffff00ff00ff00ff00fffffff0f0f0f0f0fffffff0f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ffffaaaaffffaaaaff00aa00ff00aa00ffff0000ffff0000ffff0000ffffffffffffffffffffffffffffaaaaffffaaaa
  | 2, 2 => 0xcccccccccfcfcfcfcccccccccfcfcfcfff00ff00ff000000ff00ff0000000000000f000f0f0f0f0f000f000f0f0f0f0f00ff00ff00f000f000ff00ff00f000f0aaaaaaaaffffaaaaaaaaaaaaffffaaaaffccffcc00000000cccccccc0000000033333333330033003333333333003300ffffffffffaaaaaaffffffffffaaaaaa
  | 2, 3 => 0xff000000ff000000ff000000ffffffffffffffffffffffffffaaaaaaaaffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000aaaaffffaaaaaaaaaaaaffffaaaaaaaacccccccccccc0000cccccccc00000000ffffeeeeaaaaaaaaffffeeeeaaaaaaaafffcfffc00000000fffcfffc00000000
  | 2, 4 => 0xffffffffffffffffffccccccffccccccfff0fff0aaa0aaa0fff0fff0aaa0aaa000000000ffffaaaa00000000ffffaaaaaaaaaaaaaaaaaaaaffaaffaaffaaffaafffff0f0fafaf0f0fffff0f0fafaf0f0ffffaaaaffffaaaaffffaaaa00000000fffffffffffff0f0fffffffffffff0f0ffffff00ffffff00ffccff00ffccff00
  | 2, 5 => 0xfffffcfcfffffcfccccccccccccccccc0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a00005555555555550000555555555555ff00ff00ff00ff00ff00ff00ffffffffffffffff00005555ffffffff00005555f0f0f0f0f0f0f0f000000000f0f0f0f0ffffeeeeffffeeeeccccccccccccccccccccccccffffffffcccccccccccccccc
  | 2, 6 => 0xff00ff00ff000000ff00ff00ff0000ffffffffeeeeeeeeccccccccccccccccf0fff0f0f0fff0f0f0fff0f0f0fff0f0fffffffffffffffffffff0f0fffff0f0ffffffffaaaaaaaaffffaaaaaaaaaaaaccccccccccccffffccccccccccccffff000000ff000000ff00ff00ff00ff00fff0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 2, 7 => 0xffff0000ffffffffaaaa00000000ffffaaaa000000000000000000ff00ff0000000000ff00fffffff0f0fffff0f0fffff0f000000000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff33333333333333333333333300000000ffffffffffffffff3333333300000000
  | 2, 8 => 0xff00ff00ff0fff0fff00ff00ff0fff0fff00ff00ff33ff33ff00ff00ff33ff33ffff0f0fffff0f0fffff0000ffff0000fffff0f0fffff0f0fcfcf0f0fcfcf0f00000ffff0000ffff0000ffff00000000ff00ff00ffffff00ff00ff00ffffff0000ff00ff00ff00ff00ff00ff0000000000000000333333333333333333333333
  | 2, 9 => 0x3333000033330000333300003333ffffffffffffffffffccffccffccffccccccccccffccffccccccccccffccffcc000000000000ffff000000000000fffffffff0f0fffff0f0ffffc0c0ffffc0c033333333303030303333333330303030ffff0000ffffffff00000000ffffffff00000000ff00ff0000000000ff00ff00
  | 2, 10 => 0xffffccccccccccccffffcccccccccccc0000000000000000ffffffff00000000ffffffffff000000ffffffffff000000000f000f000f000f000f000f000f000f000000000f0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffccfffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000
  | 2, 11 => 0xfffffffffff0fff0fffffffffff0fff0fffffafafffffafafffffafafffffafafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc0000000000000000ffff0000ffff0000fffffffffffffffffcfcfcfcfcfcfcfcfff0fff0fff0fff0fff0fff0fff0fff000000000333333330000000033333333fffffffffffffffff0f0f0f0f0f0f0f0
  | 2, 12 => 0x330033003300330033003300330033fffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff00ffffffffffffccccffffffffffffccccffffffffffffffffff000000ff000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ffffffffffccffccffffffffffccffcc
  | 2, 13 => 0xffffffffffffff00ffffffffffffff0000ff00ff00ff00ff0000000000000000ffffff00ffffff00ffff0000ffff00000000000000000000ff00ff00ff00ff00ffffffffff00ff00ff00ff00ff00ff00ffffcccc00000000ffffcccc00000000ffffeeeeffffeeeeffffeeeeffffeeeeffffffffff00ff00ffffffff00000000
  | 2, 14 => 0xfffffffffcfcfcfcfffffffffcfcfcfcfffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff000000ff000000ff000000ff000000ff0000ffffff00ff00ff00ffffff00ff00ff00f0f0f0f0fffffffff0f0f0f0ffffffff0000ffff0000ffff0000000000000000fffffffffafafafafffffffffafafafa
  | 2, 15 => 0xffffffffffffffffffffff00ffffff00ffccffccccccccccffccffcccccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80300180802003
  | 4, 0, 0 => 0x2004000c40202c14094040100e0040200c0c054010040c054
  | 5, 0, 0 => 0x100e0a04815400110e028121250001002060283143604008580c0560001002160d015400040b018320550005c30010781540017020040c05500044021607815400010b0182a05500034080b0a025400040084c0c05500020080703015400080200400125000440210078394000d0201c00095
  | 5, 0, 1 => 0xa408010b01940004008a0140550009c0801030154000400828121f500034040f1301540004008184a055000100210030914000d0200c1e05500010021600015400040085846055000100210110154000d010041e055000104201030154000d02070401f5000103c1d050254000400840000e5
  | 5, 0, 2 => 0x100216050154000d158a838005
  | 6, 0, 0 => 0x1038330800012c00068702c140a8158000d0e040401502b0001a27020701e0560002022010803c0ac000400420060a8158000419004200a02b034081c0b0505e057000106216078b00ac0006810382018015800040383c122c02b000081c008580c056068103810100bc0ae000681038101701580004168401e2c02b000081c0a024581f6
  | 6, 0, 1 => 0x34081c0b0e80ac000681038101b8918002902004200a04b0000801080180a0e600034081c080001cc0002004140902849800041c8401e0902b0001a38020701e2460003408010b0dc0ac000685c081c0a0158000d020d82c0f02b0001a350e0401e246000342e1c078540ac000681038000487d800340c070260f02b000081c0983c58056
  | 6, 0, 2 => 0x3408010b1040ac00068103816200158000d0203c7e3e02b0203604008400c0570001038160a0b00ac00068a8081c00025800040e040402c02b0001a171e8701e056000702c0f0a8b00ac000689c0801078158000802004201a02b0001a04078944c056000f008010803c1cc0006810200f130918000d020ec2c0f02b00010040801832056
  | 6, 0, 3 => 0x1002100002496c00068109413078158000d02124380f02b0001a040803c900560011c1a040e03c0ac00068106c10078918000d158701e4602b0001a040e04082246000343810078248ac00068100e0f048158000d0202c1e0902b0001a040e04044056000100210031100ac000b810380f160158000d21840840902b000520d020042c0f6
  | 6, 0, 4 => 0x34081c0b1480ac00068102c37130158000d0200428090fb0001a040083c1251600034081c0801848c0002140200a048158004f020702c0f02b0001a2b0207000126000f008010b03c0ac000687000090a8498000d158a8020f02b0001a04008580c05600034081c081380ac00021342c0f160158000d020c4980f02b0001a040e05800056
  | 6, 0, 5 => 0x34081c081601cc000689c080f130158000d021402c0f02b0000801050246005600034081c080800ac00068103816100158000d0215c381602b0001a042b0701e0560003408310803c48c000689c081c1b81580008068100e0f02b0001004008580c056000201a040e0503ec00068701e152a8158000d02150380f02b0001a040e03ca6056
  | 6, 0, 6 => 0x34ba1c0803c1cc00040100210000158000802004202302b000520d020581e266000340816208980ac000681038102e0158005b0e0405e0902b000520d020702c376000ac0801080280ac00020700009160498000d0203c7e2602b0000210050242a05600034081c049683ec00020600216078158000d021641e0902b0001a040084c1e056
  | 6, 0, 7 => 0x340865078240ac00068102c06130158000d3218c200902b0001a040085828056000d0301c0b03c0ac00068ac541c1b8158006202004200602b0001a040084040056000340216078540ac00068109a16078158000d02070206102b000520d13810380f6000344e040e1040ac00068103816300158000d02070125f0930001a040e040bc246
  | 6, 0, 8 => 0x3408310b0dc0ac00068106407078158000d13810380602b0001a04038246e056000340816079980ac0d0d810381607815c003c0207014090930001a040e058b0056000342e040083c0ac00068701e250a8158002906810381620b0001a040e028121f600010200a048640ac00000100216030154000d158a81e2602b0001a1c0803c2a246
  | 6, 0, 9 => 0x340813078980ac000689c08310781580004008581e2c02b000301c081ac12056000a41a2b150701ec0006810382035015800290681038160330001a040b03c3205600034ba1c0b03c0ac0006810382805015800690e0401e0902b00010040f0040c05600034081c0b1680ac0034070200a048158000d33810380f02b0001a040a0244c1f6
  | 6, 0, 10 => 0x34562a0e0180ac0006810020f028318000d021282c0f02b000e004008401e056000a48e0d020701ec00068101e09378158002906810621607b0001a041885882056000207004008180ac00069b83810079b580029068100e0f04b0343604008581e05700034081d07824d8c00020701e2516015800340c070200f123000081c0803c58246
  | 6, 0, 11 => 0x3408310b0180ac00068443810078398000d0201c0c0902b0001a0400800121260003408160a0980ac00068102020130158000d021d0200f02b0001a16078982a0560003408360983c0ac0006810421c078158000d0b8d4380f02b0001a1c0b0dc2a05600034e610390240ac00068103816050158000400840e20902b0001a380207040056
  | 6, 0, 12 => 0x443810050240ac00068103820028498002904010021003300008780e040120560002008010301424c0031034541c078158000d13810381402b0001a040803c12776000201a040e00024c0006990e616078158000d0b8101e2602b0001a270e03c2a05600010ec1c0800012c000685c081c1b815800043a870200a04b00008010802812056
  | 6, 0, 13 => 0x342e040e1040ac00068106213078158000d021f42c0f02b00008160789858056000340816078f80ac00069f0202f04815800343d8701e0902b000081c0b0dc580560003408210083c0ac00021e82042048158000d02128200f123000080108024f2056000a41a040e04040c00148343816078558000d0e058821502b000081c0e84014096
  | 6, 0, 14 => 0x103810078250ac00020740210050258000d0203c4c050630001a2b150702805600034703d0e03d08c0013810380f160158000d088702c0f02b0001a1c0b0182a056000200801080280ac00068103809418158000d020581e8202b0010204008581e056000110010050240ac00068701e7f0a8158000d021f82c0f02b000520d0b810380f6
  | 6, 0, 15 => 0x340831080800ac0006a28200f048158000d158100e0f02b0001a040e04112246000346216078540ac000681c1e090a81580004008400c8802b0001a2b02070281f600034221c0a02424c00148103816078b1800040e058822c02b0001a1c0a0242a1f6000100210438280ac000685c301c078158000d0b810380602b00008860802812056
  | 6, 1, 0 => 0x3408860b03c0ac0006870260f0a8158000d0b810620f02b0001a040e0811e05600034081c07a380ac00068103c1d0a0258000d020041e2502b0001a2a0e03d1a05600034708c0e03c0ac00068100009130498000400828d40902b0001a04008401e2460003408310b0500ac00068f5161007825800040f004140902b0001a040385012056
  | 6, 1, 1 => 0x4010020618015800040e058802c02b0007004008281205600011201c0b03c0ac00068ac7a1c0787d8002b150701e2c02b000081c0b01858056
  | 7, 0, 0 => 0x20081c08050580570003408320e0406e05700034084a078246005700034081e008246e057000340801081001205700034081c0782526057000a41a040f0701e097000201a040e0580c057000201a3d0e0401e6d70003408100d0244c057000203810078545805700034081e0e83c12057000f0221c0803c124b7000a41a040e03c1292700010200604898580570003470040e03c12917
  | 7, 0, 1 => 0x34541c078242a05700034081c080253405700034081c080180a847000201a044c8401e057000102040048985805700034081c0803d30057000352e10078242a96700034d01c0805012057000352a040e0401e05700034081c0502460057000201a040083c0a1270020408010801812057000109a010803c1205700010ec010803c12057068103810050bc1205800250520d020041e097
  | 7, 0, 2 => 0x34562a020701e05700034081c0827c120570001038104f02458057000a4100d02004200f70003438104e8242a057000201a04008408205700034081c08270120570003408180e0581e057000201a040e040800570003456044b8401e96700034081c078c0880570003536040e03c0a12700034221c08018120570003438091b8c02a057000349410078242a057000001a27020701e056
  | 7, 0, 3 => 0x34081c0829428057000a41a9b02070200f70003408010808c12057000341e09180982a057002901a040e0581e05700034084a0805012057000343810050242a057000a41a1c0828c1215700034701c0a0242a0570003454040e050120570003544040e0401e057001881a040e03c0a1270003456040e0dc6005700250520806810380f7000345604250401e057000354204500401e057
  | 7, 0, 4 => 0x201a04188581e0570003408010828c12057001881a041b0401e057000340886078240a127000a4c40d02070200f7001881a040e040820570003438100785488057000345604078c04c057000103810049685805700034080108000120570003456040e0401405700034081c082a0a4057000a41a2b0207020a3700034702b0207028057000a41a04538701e097000354c040e0401e057
  | 7, 0, 5 => 0x10f41c080501205700000520d020702c0f6000001a040e0588205600034081e0e01812057000201a040e2b41e057000a41a04430401e0970001038ac078245805700034081c08050880570003438ab078242a05700034081c030252405700010381007aa858057002a4081c0782458057000103806048b00a12700034561c080dc2a05700010380f048b00a1f7000340814048c04c057
  | 7, 0, 6 => 0x345604080504c05700034c8730782460057000103810078b00a0e70001038143502458057000347004008246e05700011621c0803c58057000a41a040e04034097000342014048982a057000201a040e04000057000a4081c08018122c7000345610078982a05700034081c07825600570003438af078242a057000a41a1c078242aae700010200f0486458057000340801078240a6c7
  | 7, 0, 7 => 0xa4081c08100122c7000201a04008400c057000a41a0419070200f7000f008860803c124b7000a41a040f0041e0970003408970e0581e0570003470040e050121f700020084d0803c580570003408630e04012057000103840048b00a1270003408b30e0401e0570003408320e03c0a1270020408010808c12057000347004190041e057000340801078255c057000340801082c812057
  | 7, 0, 8 => 0x201a380203c4c05700034080108024a4057000209e040e0401e057000340801082d81205700034c87308050120570003408a70e018120570003470040e03d1a05700034702b1e8701e057000207804008401e0570003536040e0400c05700034081c082d412057000f0081c08068124b7000340832008406e057002d0081c0803c12057000f070040e03c124b7000201a38020706e057
  | 7, 0, 9 => 0x1a040e0580c056000a8081c07824580570003438105d8242a05700034561c078540a12700034081c080dd1a0570003408860801812057000112e10078245896700034081c0805040057000a41a2b020701e3070003574040e0581e057000f0081c080246e4b700011721c0801812057002e01a040e0401e057000a41a1c0782460157000356e040e03c12057001881a040e0400c057
  | 7, 0, 10 => 0x343810448242a057000201a040e040a40570001038104e82458057000f00810078244c4b7000201a04080dc4c057000201a040e0416c057000343814048540a127000001a2b150701e05600034081c0818088057000d0304a0803c120570001038091b8c05805700010941007824580570003408bc080246e057000347a040e03c121f7000343806048555c057000e0380f0485458057
  | 7, 0, 11 => 0x34084d0803c1205700034081c08304120570001038100502458057000a4081c0828c122c7000a41a2b0e0401e15700034080f048c07c057000e0081c0a02458057000340810078991a05700034081c07825800570003456040e0500a127000340801082fc12057002f8520d0e0401e157000e056040e03c58057000354c04008401e0570003456040e04176057000e17a040083c12057
  | 7, 0, 12 => 0x34200f048f82a05700310081c0802812057002501a2b020701e0570003408320e0400c057000ac081c080dc5805700035861c080bc12057000340810078258496700034081e0081812057000a41a2b02070201470003408010803d10057000347a1c080246e6d7002f81a04008401e057002501a1c078242a0570007020091b85458057000a41a1c0805012157000101e091809858057
  | 7, 0, 13 => 0x340801048dc0a1270001038af0782458057000201a1c0b03c2a0570003456040803c7c057000001a040e050121f6003181a040e0401e0570020408010782460057000347a10078244c6d7003198a040e0401e057001881a04188401e057000401e0913054580570001038ab0782458057000a41a38020041e0970003470040e10012057000201a040e0417e0570003408750e04028097
  | 7, 0, 14 => 0x10381007825920570003470c80e03c12057000201a040e05828057000001a04188581e056000201a04280401e05700034221c0782460057000343806048c02a05700034081c0803d8e0570003456040e0401e247000001a040383c120560001020140489858057000201a040e040400570003408320083c0a127000201a042b870200570003408100a0247c057000ac08100789858057
  | 7, 0, 15 => 0x3470040e08c12057002045604008401e057000201a040e0dc0a127000343810078540a84700034081c6605012057000200818008401e057000a41a0419004200f700250520d0207012377000103801080281205700034081c0832c12057002040210078242a057000a4100d1c010380f7000201a3802070820570003456040e01860057000a41a04008401237700034081c0802594057
  | 7, 1, 0 => 0xa4100d0207020377000201a04078980a1270003408ce0803c12057000356e040083c120570003470040e28c12057000201a17020701e05700034561c080182a0570003470040e0001205700034081c07a340a12700250520d0203c12267001881a040e04c1e05700190e610078245805700034081c0b03c2a0570020408010805012057000340801078240acd7000340810200244c057
  | 7, 1, 1 => 0x3470040081812057000701e090a8b00a12700034081c6883c1205700034081c0821c2805700034081c08024b4057000201a040e03c0acd7000a4100d020401e26700034081c0803da0057000201a04081044c057000e0084d0782458057000a4081c07824602c700034081c6783c12057000a41a040e0401e8d700034081c0e8402809700034081c0b03c5805700034221c0805012057
  | 7, 1, 2 => 0x34081c0a02524057000201a046a8401e05700034380f350242a057000a43810078242a2c70003456040e03d24057000103814048b00a127000340810000244c0570003470040e2c812057000343c1c078242a05700035a8040e0401e0570001038105d82458057000ac081c078b00a127001881a040e040bc057000340810118244c05700034380f04855240570034c381007825a4057
  | 7, 1, 3 => 0x368081c0803c12057000201a38020700c057000a4081c08050122c70003408106c8244c057000a456040e0401e2c700034081e0e05012057000201a040083c6005700034081c08360120570003408016b83c12057002f852040e0401e2c70003456040f0701e057000340810518244c05700034081c0835812057000d0301c0822412057000109a10048dc580570001038104482458057
  | 7, 1, 4 => 0x201a04268401e057000a41a040083c1212700034081c200240a127003741a04188401e057001c01a040e0401e0570003536040e03c6005700034081c008581e05700250081c0782458057000201a040e040c005700034081c0a03c121f7000340832008400c057000d030010803c12057000d0080108018120570003438dc078242a05700010021007824580570003438106d8242a057
  | 7, 1, 5 => 0x20081c0b03c58057000347a040e0581e05700034081c07825be057000f0081c08018124b70003470046f03c12057000a41a040e0408009700034080f048995c057000340810590244c057000352a38020701e0570003470040e024a4057000347004048dc4c0570003470040e2d81205700010200f048f858057000201a010803c2a057001881a040e03c600570003408800805012057
  | 7, 1, 6 => 0x3536040e04028057000201a04080184c05700034081007b1c7c057001881a1c0803c2a05700034081c0803dc4057000103806048c058057000a4100d020701e1270003408bc0801812057000201a040e1040a12700034081c08025c205700034081c080191a0570003408860782460057000201a040084028057000d010180e0401e05700034081c0a025c005700034081c081c412057
  | 7, 1, 7 => 0x44381007824580570007020060485458057000340810049484c05700034081c398581e057000d01a040e04c1e0570003408105b0244c057000001a1c0b03c2a056000103810078b00a847000350c10078242a05700034081c000240a127000a41ae402070200f7001881a040e04028057000a4100d02070204170038c1a040e0581e0570003408a70e05012057000001004008400c056
  | 7, 1, 8 => 0xa41a040e04000097000ac081c08018580570003408320e03c6005700034088608050120570003470040e03d10057002f81a38020701e0570003438100d0242a057000345604430401e057000a41a040e0404609700034081d0084028097000001a040e0404005600034087b0e03c12057000347a1c08018126d700034381007855ca057000201a38020c41e057000201a040e040b0057
  | 7, 1, 9 => 0x201a04188406e0570003552040083c12057000340801030240a127000340801078240a1f70003408e80e0401e05700034081c0a39c1205700034081c080281205700034080108024b4057000109a0f048b00a127000201a040803ccc05700035cc040e0401e0570003470042803c12057000343814048555c0570403436040e0401e058000103840048c058057000001a040e05828056
  | 7, 1, 10 => 0x1a17020701e05600010380f04a48580570003470040e03c12ea700010f41c0803c12057000702040048545805700034081c082206e057002f81a040e0406e0570003408015603c120570003408105f8244c05700034641c0803c2a057000a4084d0803c122c7000343c01078242a0570003408010803d5405700034081c081c81205700034081c0b03c8805700034081c0803dd2057
  | 7, 1, 11 => 0xa41a040e041640970003408010803c0a0e70003408010a1a81205700034081007a204c05700010380f3502458057002f81a040803c4c05700010ec1c08018120570003408320e04028057000a41a38020701237700034081e008501205700250520d020700c097000201a040e040b4057000ac081c0810058057000103c1c0782458057000a41a04008400c0970003456040f0041e057
  | 7, 1, 12 => 0xa4100d02070200670003408ed0803c12057000201a040803c320570001038dc078245805700034561c078c02a057000201a5d0e0401e05700034081c078248c057000a41a380203c12267000201a040e2b01e05700034c8730827412057000a41a04760701e09700034081c66024b4057000201aa9020701e057000201a040e0180a127000a5d60d020701e097000201a040e03c0a1f7
  | 7, 1, 13 => 0x34081c08024f2057000347a040e0401e84700034081c048dc0acd7000a41a04080246e26700034081c07825e20570003470046a83c120570002008010803c5805700034081c0803de00570003456040e0506005700034081c083bc12057000201a040e050d40570016c081c080501205700010381007825dc4b700034081c049480a1270003408091b8980a127000343814048c02a057
  | 7, 1, 14 => 0x3470042683c12057000109a10030245805700034081c08051ea0570003408d5080246e05700034081c0803c4005700034081c08051e80570018868180e0401e05700034080f048980acd700188081c0803c5805700034084a082241205700034561c080502a05700035e6047903c1205700034c8040e0581e057000114e1c07824580570026c081c0803c58057000a41a040e04012527
  | 7, 1, 15 => 0x3470040e3e01205700034702b020041e057000701e090aab85805700000081c0b03c580560693c081c08050120580003408320083c6005700034080108274120570003408f70e0401e057000110c1007824580570003408570e0240a127000340801048dc60057000201a041883c0a12700034081c0b0501e057000347001078242a0570003454040083c1205700034081c003d812057
  | 7, 2, 0 => 0x340210048dc2a057000347004030244c057000201a044b8401e96700034084d080246e05700034081c08025f405700034081c7c8401e057000a41a042b87020097000a4100d020c4200f70001038100d02458057000201a0418840820570003408010802812057000a41a0400841460970003470040085012057000340850078240a12700034081c35024b4057040343604008401e058
  | 7, 2, 1 => 0x34861c080501205700035f8040e0401e057000345604008406e057002041a040e0581e0570001002100a02812057000201a040e0dc600570031408010803c120570003464010803c2a0570003408fb0e04012057000201a04250401e0570003456041b0401e057000109a102002458057000201a380e03c2a057000a41a04280401e097000201a2a020701e0570003408010803c88057
  | 7, 2, 2 => 0x3518040e0401e05700034087d0803c88057000340810078247c05700034081007825fa0570003408015783c12057000201a04078c04c057000a41a040e0246e1270003408320084028057000201a040e04014057000a4100d0207020a3700010641c0803c58057000201a380207028057000103c0107824580570003408015583c12057000d0301c080246e05700034081c078c11a057
  | 7, 2, 3 => 0x34081c07b892405700034081c0803e04057000201a10078982a05700034081c8083c120570003408010840012057000701e09180545805700034081007bfc4c057000f056040e0401e4b7000a41a04078244c127000218a040e0401e05700034081c0b03c4c05700034081e4b83c12057000d03010078244c057000f03810078242a4b7000201a1c080dc2a05700034081c08025fc057
  | 7, 2, 4 => 0xac38100785458057000a41a046a8401e097000201a04188400c057000a5700d02070200f700034081c0821c140570003470040e418120570003470040e024b40570001039050782458057000201a04080504c0570003409040e0581e057000103814048c05805700034081007b1c4c057000a41b03020701e09700034081c080511a057000ac081c078c05805700034081c6603c12057
  | 7, 2, 5 => 0x201a64398401e05700034020f048540a127000ac081c0805058057000a41a38020700c097000347004078243205700034084d078240a12700034081c0821c1e05700036121c0803c12057000a41a040083c1230700034081c20024600570003610040e0401e8470007020140485458057000d01a2a0e03c120570003409070e0401e05700034081c0801910057002f81a040e0400c057
  | 7, 2, 6 => 0xa41a010803c12157000343810200242a057000001a040e000121260003408010a0240a127000d0301c078240a1270042c08b90e03c1205700034081c082a86e057000a41a04268401e097000e0080107824580570036870040e03c1205700034081c051a8120570003552040e0246e0570003456040083c0a1270003470040e03c0a0e700034081c048dc0a1f700034081c850401e057
  | 7, 2, 7 => 0x3456040e0408005700034080f048980a1f7004401a040e0401e057000340810048dc32057000a4100d020701e307002f8520d02004200f700250520d0e03c12157000201a040e10460057000340801082241205700034081c080261e05700034081c07825240570003470048703c12057000121a1007824580570003618040e03c12057000340810049684c05700034081c560246e057
  | 7, 2, 8 => 0x201a040e04176057002501a040083c12057000100210048dc5805700034081c080dc0a0e700034081c08448120570003408b10e0406e0570003408ac078244c05700034081c0802622057000a41a04008402809700250520d15810380f7000a468180e0401e09700034081007aa84c057000201a1c078540a127000355204078244c057000a41a2b02004200f7000340806048980a127
  | 7, 2, 9 => 0x686c081c078240a128000343810118242a0570003408100782628057001881a04250401e057000340810078980a0e7000340814350244c0570003470040e03dc405700010381007c4c58057000a4100d0e0401e157000201a1c081042a057000201a040e0500a1270001064010803c5805700034081c030240acd7000a41a0408018122670002070040e03c5805700034081c0002460057
  | 7, 2, 10 => 0x10381007a34580570003456040e040000570003408010302460057000343810518242a0570003470044b83c129670686c081d0803c1205800250100d020701e05700020081c080dc5805700034081c083d0b40570003408970e04000097000343810000242a057000109a0f048c0580570003408d5080181205700034081c07825c0057000201a04008581e057000a4100d0207020147
  | 7, 2, 11 => 0xa41a38020714609700314081c0846812057000201a040e0401e24700134200f0485458057000201a043e8401e0570003632040e0401e057001881a040e0581e05700020081007898580570003470040e2741205700012301c0803c12057000201a040803c7c05700034081c0845c1205700011781007824580570003470042503c120570031409160803c1205700034081c078262a057
  | 7, 2, 12 => 0x34084a080246e057000201a043f0401e05700034701c048dc2a057000109a100a02458057000201a040e018600570003454040e0246e05700034381007c6c2a057000340897080246e967000ac084d0803c58057000344e040e0401e0570003422010803c12057000340210030242a05700034081c049680a12700034084d08018120570003470040e028120570003408010803c0a847
  | 7, 2, 13 => 0xa41a040e01812127000201a040803d0405700034080f048640a12700034081c07b9c12057002041004008401e05700034702b020706e05700034081c0803dca057000d0301c0801812057000a41a040e040125a700034e610078263e057004781a040e0401e0e7000103810078263b1c7000f4381007824586d7000343810590242a057000345604008400c0570003470040e03c88057
  | 7, 2, 14 => 0x3470040a0244c057000a41a040803c1219700034081c080dc88057000340920080501205700010020f048b00a12700034702b0203c4c05700034084d08100120570003408b10e03c0a127000201a110e0401e057000201a1c080182a0570003408104e8244c05700034081c04948600570003408091b8c04c057000a41aa9020701e09700034700f048982a057000345404078244c057
  | 7, 2, 15 => 0xa408010803c122c7000343810049482a0570003420091b8982a057000a41a0492070200f70003438105b0242a057000201b23020701e057000a41a0458870200f700034081c081040a0e70003644040e0401e057004857a040e03c1205700000080108028120560042d7a040e03c120570003408010782524057000340810050244c057000a41a040828c1226700314081c080246e057
  | 7, 3, 0 => 0x10381094024580570003409270e04012057000201a041883c600570003409260e0401e057000201a040e03d240570003408016e03c120570003408ab078244c05700020081c078b00a127000103810078b24a0570003456040e040a4057000345604080dc4c0570003456040e0416c0570025052040e03c122c7003140810078244c0570003408100789888057000340801079a812057
  | 7, 3, 1 => 0x4ac1a040e0401e057001881a040e04112057000103810118245805700010380f048b254057000103833080181205700034081c188581e0570003408500782460057000a410040e0401e2c700020081c08104580570686c0801078240a12800034081c0383c120570016c081c0803c12057000201a040f0701e0570003408af078244c0570003408570e024600570003456040e04252057
  | 7, 3, 2 => 0x34081c080195405700034a010078242a0570001038105182458057003741a040e0581e0570003552040e0181205700034381007a202a057002f81a1c0803c2a05700034084a078240a12700034081c030240a1f70001038100002458057000353604008401e05700034092c0803c12057000340801078262a05700034c873080246e057000201a310803c2a0570003408d5082c812057
  | 7, 3, 3 => 0x3470040e22412057000a41a040e0246e307000a41a04250401e097000345604280401e0570003408100302432057000a41a380e03c12157000a41a2a020701e09700034081c050240a12700034081c0803e5a057000d01a040e0581e05700034081c0803dea05700034081c5601812057000201a0418840280570003470040e2ec1205700034081c0803de8057001881a04008401e057
  | 7, 3, 4 => 0x34221c6e03c12057000a41a040e040140970001002100302458057000201a04538701e057000a41a38020702809700034081c080180a0e700034020f048555c0570003408b10e0400c05700034081c079100a127000001a04008581e0560003438091b8540a127000a41a3815810380f7000201a040e03e5c057000a41a040e0413a0970003408500805012057002f8520d1c010380f7
  | 7, 3, 5 => 0x10021007828120570003470040e4bc12057000347004078247c057002f8520d0207020377000a41a040e0401e44700034081c081048805700034086e0e0401e057000a41a1c080246e157000341e09130540a12700010380f04ab8580570001038105902458057000e0081c048dc5805700034080108068120570003456040e0dc0a127000a41a040782460267001881a040e0401e247
  | 7, 3, 6 => 0x3408100782662057000340810448244c057004781a040e0581e05700034081c08024be05700020081c0801858057000f01a040e0401e0e700034380f048540acd7000a41a10078244c157000201a1c078555c057000340814048980a127000001a040e0401e246000201a04430401e057000e0080f0489858057000a41a2b0207020377000345604078980a12700034081c9803c12057
  | 7, 3, 7 => 0x2501a04078244c0570001020091b8985805700035aa10078242a0570001038105b024580570003666040e0401e0570686c30010803c120580686c08010801812058000340810048dc7c057000a41a04080501226700034081c084c81205700034087c08050120570003456040e03c0acd7000a41a2b020401e2670001002102002458057002501a040e0246e057002f8520d020401e267
  | 7, 3, 8 => 0x2008900e0401e0570003408d508050120570003408310803c0a0e7000201a040f0041e05700034089708018129670003470040e03c0a8470003456046a8401e05700034020f048c02a0570003668040e03c121f700034c873078240a1270003422860803c12057000201a040e0586e05700034084d07824600570020470040083c1205700010381004948580570003408350e0581e057
  | 7, 3, 9 => 0x34702b020700c057000a41a64398401e097000201a040b03c4c0570003408010a02460057000d0301c07824600570001038104f8245805700034221c08068120570003456040083c6005700034084a080181205700020081c0810058057000201a040e0426c057000347a040e04000097000340935078244c05700034701c030242a0570003454040e018120570003408070083c12057
  | 7, 3, 10 => 0x34081c0803e7605700034084d08050120570003456010803c2a05700034221c080246e05700034081c9d03c12057000345604268401e057000201a1c078c02a05700020081c008400c05700034081c080dc0a8470001038105f82458057000340806048c04c05700034081c080267205700034081c0802670057002040801080246e057000349a10078242a057000340810078266e057
  | 7, 3, 11 => 0x345604008402805700010a0100782458057002f408010803c12057000a41a1c078242a127000340810078980a847000201a040e0506005700010381007a2058057002f8081c0803c5805700010ae1c08024580570003402100a0242a05700314081c080181205700034081c081ac12057000f0081c080281205704034081c080505e0580002008310803c5805700034081c0801888057
  | 7, 3, 12 => 0xd01a040e0401e247000201a1c080502a0570003408866e03c120570001038091b8b00a127000343810078267e6d7000a41a040e041120970018a7c040e0401e057000100210078267a057000345604080184c0570003678040e03c12057000201a27020701e057000a470040e03c122c7000a41a2b020701e127000d0301c0805012057000342210078244c057000342006048982a057
  | 7, 3, 13 => 0x201a38020041e057000343810078268605700034081c0803e4a05700034080f048992405700012841007824580570003408100782682057000100210030240a4b7000a4081c080246e2c7000101e09130b00a12700034080f048f80a12700034081e0e0246e05700034081c081001205700034088b0803c1205700034081c080268005700034081c08000124b700034081c048dd24057
  | 7, 3, 14 => 0x368a040e03c12057001881a38020701e05700034081c5683c88057002040801078240a127000201a041b0401e057000a4100d020702c0f7000201a040e0588205700034081ca20501205700034080f350244c05700010380f048b00acd7000a40810078244c2c70003408310803c88057000a41a040803c123e700034c8730801812057001881a350e0401e05700034081c0496860057
  | 7, 3, 15 => 0x3408b10e03c600570003456040e040b405700034221c078240a1270003408010803d1a057000343806048540a127000347027020701e05700034380f048540a1f7000f01a040e0581e05700011aa1007824580570003409460803c120570003408dc078244c057000a41a040e01812307000f008010803c124b7000201a04008406e057000343810049682a05700034080f048c032057
  | 7, 4, 0 => 0xa41a110e0401e097000a41a1c08018121570003552040e0501205700010301c0802812057001881a040e0406e05700034200f048642a057000e0081c03024580570003456040e0180a12700034088608068120570003408a70e0246e0570003456040e03c0a1f70003470044303c120570003536040e0406e0570003409470803c1205700010020f048c058057000a50204008401e097
  | 7, 4, 1 => 0x4200f04854580570003408100a02432057000343810078540a0e7000a41a2b0207020067000343814350242a05700290081c0802812057000109a100782458057000201a040e040740570003456040803c32057002f8520d02070200670002078040e0401e4b70003536040803c4c05700034081c08026940570001038100782692057000109a1007826900570003470040e06812057
  | 7, 4, 2 => 0xac08010803c58057002501a040e0181205700034094e0810812057000103810a68245805700034081c0803e3605700060381007826980570003456040e050d40570003438091b8555c0570003696040e05012057000001a040e0586e05600020081c078c058057000201a045e0401e057000201a041d8401e057000340886080246e057000347a010803c126d7001881a040803c4c057
  | 7, 4, 3 => 0x341e09130555c057000001a040b03c4c056000340810030247c057000a4081c0782458127000e0081c2002458057000f01a040e05012127003ac1a040e03c12057000347004190701e0570001002100a024580570003408b10e04028057
  | 8, 0, 0 => 0x343810078242b5002c000081c0803c1226160160000d02070200f048f80b0000681038330803c12058000001a040e040125202b800000d02040123713015c00000681038105b0240ae00408103810078245805800034081c0803c134f02c000000806810381003015c000d020702040078240b00004034081c0803c0a6d8000366838020701e0902c0001a040e0401e098e81600000068e0080f048980ae000403574040e0401e058
  | 8, 0, 1 => 0x3408180e040123702c000000d0215c381004815c000da90103810078240b000000201a04188401e05700034081c0803c133f02c0001a04008401e090a8160000482070200f048b00b0001e034081c078240a128000001a040e0417e0902b800c40d15810381007816000a4068e0081c078240b0000681038100a024b40580042c1a04008401e0902c000520d020702006048160000d025443810078240b000068f4081c5583c12058
  | 8, 0, 2 => 0xe0081c0803c122c02c0001a2b9f010381007816000000681038091b81424e00520340810078244c058000201a040e0401e1502c0001a040e040284204816000001483470040e03c12e00068103010078244c05800034c8044b8401e0902c0001a040e0401e09a98160000006810a010078240ae00858201a040e0401e058000a4780d02070200f04c000000d02070200f44015c000d02004200f048b00b000002f81a040e0401e057
  | 8, 0, 3 => 0x347a04008401e0902c000520dab01038100782600008068103810078141d0000003408d50803c120570003408970e040123702c000680d020701e09180160000d3201038104e8240b000aa834081c0803c12058000001a040e03c120566b800002906810200f04899c000d0207020b6078240b000068e008970e03c1205800034081c0803c135402c0000029068103810048ddc0000068101e091301424e0004034081c0803c58058
  | 8, 0, 4 => 0x3408570e0401e0902c0001a040e0401e09ac816000a406810380f04814250000681038100a02812058000340801ac0401e0902c0018a0d02070200f048160003406870200f048540b00006d5c081c0803c12058000001a38020700c0902b8001a044b8401e09130160000d0207020bf078240b00006810301c078240a128000001a040083c123002b800100d020700210078160000d1c2e8081c078240b0001e034081c0801812058
  | 8, 0, 5 => 0x201a040e560200f02c000000d02004201404815c00001a0603810078240ae00000345604008401e05700034081cad840280902c000000806810380f18015c002952034081c0803c13000068e0081c078240a1f800034081c080246e0536c000000d008401e090a815c00340681038100a0240b00006812b4010803c12058000201a3d02070200f02c000000d02134200f04815c0034068ac081c0803c0b0001483408180e0401e098
  | 8, 0, 6 => 0x100d02070201402b8001a040e0401e09490160000d02072ba100a0240b000068ac081cae8401e0580003408010803c120525c000100d02070e6100781600000040343810078540ae0004034095a0e0401e05800034395d0803c121502c000000d020400c0913015c002906812b81c0803c13000000a41a040e03c121270038c100d02070200f02c0001a040803c1226029b60000d1581038a00803c0b00006ae80810078244c058
  | 8, 0, 7 => 0xa41a2b02070200f02c002be0d02070200f048160000d15810381007a340b00006810301c0801812058000a41a044b870200f04c000520d0e0401e090a81600008068103810078149700004034081c0803c88058004841a38020701e0902c0001a1b02070200f048160010b068e0081c078240b000068112e1c078240a12800036bc2b02070200f02c000081c0803c122c690160000d020783810078240b00006b0c081c0805012058
  | 8, 0, 8 => 0x1a040e0401eaa02b8001a0453870200f048160000d320100210078240b0000003552040e03c12057000001a040e0181205093802160d020401e09130160000006810380f048143ee00068103810048dc2a058000001a040e040125a02b8001aba020701e090284a0000d021d43810078240b03406990081c0803c12059005801a040e0401e0902c002160d0207020091b8160000d1c010380f048b00b00006810381007825dc058
  | 8, 0, 9 => 0x201a6402070200f02c0000004008401e0916015c0000068103810078141ce0000034081c0a1a812057000001a0458870200f02b8001a04a70702014048160000d020401e09130b00b0000681002100a03c1205800000520d02070200604b80068040e0401e09160160000006810200f048640ae0006810200f048982a05800034081c080246e2c02c000000d02071580f04815c000d02070200f04d300b0001483574040e0401e098
  | 8, 0, 10 => 0x343604008401e0902c0001a040e58c200f048160000d020700210048dc0b000068103c010803c12058000201a040e0401e054b40001a381e810380f0481600000040103810078b00ae001e034081c078246005800010395d0803c122c02c001020d02004200f048160000d020703a10078240b00004034081c080501e0580003408970e0400c0902c002c40d02070200f0481600161068103810078240b000068e0081c0083c12058
  | 8, 0, 11 => 0x340810078244c3e02c000780d02070201404816000000681038091b8c00ae0000034084a0803c12057000001a380e03c121502b800000d15010380f04815c000d1c012b41c078240b00014c2c1a040e0401e098000f01a2b02070200f02c0001a040e0400c09029b600000068112e10078252ce0006810380f048540a128000347a040e040123702c0010208068103810078160003c06870200f048540b000068e0081cac03c12058
  | 8, 0, 12 => 0x5901a040e0401e0902c000000d0203c123013015c0008068103810078980b00000034081c080281205700000520d0207020a304b800000d1c010381404815c000d022f03810078240b0000681208010803c1205800034081cac040123702c000520d02070200f048560000d1e810200f048980b00000034702b020701e05700034081c07824580509400052040e0401e09160160000d02070200f049680b00006810381007826a0058
  | 8, 0, 13 => 0x34081c0803c131f02c000081c0803c122c02c720000806812081c0803c0b00000034200f048982a05700034095a0803c122602c0001a040e0501e6a0481601a040c0700210078240b2000003456040e0406e0570003470040e03c120525c00000c502070200f04815c000d02560200f048980b00000034081c0803c8805700034081c39840123702c000000d0e04012370a815c000d025683810048dc0b00014834081c0803c122c8
  | 8, 0, 14 => 0x347a040e03c1205094000520d020700210078260010b068103810030240b00052034081c0782460058005a01a040e0401e0902c0001a040803c12260292e0000d020740210078240b00006810381007826ce0580003408180e03c123002c0001a040e0041e090284a0000db30103810078240b00006870200f04856ca05800034081c080246e0525c0001a3802004200f0481600000068102014048980ae000003456040803c4c057
  | 8, 0, 15 => 0xf0081c0803c122c02c001480d02070201404816000a406810a010078240b0005203456040e0401e05800000520d020701e091838001a040c0702014048160000d020702006048b00b0000699070040e03c12058000d01a04250401e0902c0001b691581038100781600029068f4081c0803c13000520343810078242a05800034081c08018121502c000000d321cc200f04815c0008068e0081c0803c0b00006811721c0803c12058
  | 8, 1, 0 => 0x17c2906810381007b8001a040e0408009160160000d022403810078240b00014834081c398401e09800000520d0e0401e090ab800520d025683810078260000d1c010380f048152d00000034081c0a0240a12700034c8040e040123702c0000038020701e0916015c00000681038105d8240ae000003456040e03c0a12700034081c0803c140902c0001a3802070280f048160000d02070e60f048142500000034380f048540a127
  | 8, 1, 1 => 0x1a040803c123e02b8001a04080501e09130160000d0207020091b8152d000068103801080181205800188100d02070200f02c0001a38020701e0949016000004a034081c078240ae00000103810048dc5805700036d4040e0401e0902c001020d1c010380f048160000426870200f048b00b000000a41a040e0402809700034081cad8401e0902c0001a64020401e0913016000001483456040e0401ee00068112e1c0782460058
  | 8, 1, 2 => 0x34081cac0400c0902c001020d020401e091301600000068103806048c00ae0014834081cb60401e09800034096b0e0401e0902c0001a044b8702014048160000d1e8103810030240b000068e0081c078244c0580003586040e0401e0902c001020d0207020091b8160000d5d010380f048c00b000000201a040e0581e0570003456044b870200f02c00000040803c122616015c000d320120810078240b00006a5c3810078242a058
  | 8, 1, 3 => 0x34081c0803c133d02c0001a64020701e090284a000040c070200f048b00b00006ae8081c080501205800034081c398400c0902c0001aba1581038100781600000068443810078240ae00000343810030242a05700034095a0e0400c0902c000000d02070200f02a11c000d0207020091b8980b00006af4081c0803c12058000347004820701e0902c0001aba0e0401e090a8160010b068103810590240b0000020408010803c12057
  | 8, 1, 4 => 0xa41a040e040280f04c000100d0207062100781600034068100210078240b00000034081c0782524057005bc1a040e0401e0902c0001a04820401e091301600000020701e091601424e00068103810030240a4b800034081c0a03c1205094000680d020702089048160002906990081c0803c130000681038105d83c1205800290081c0803c122c02c0001a040803c122602dba0000db68103810078240b0000003456040e0400c057
  | 8, 1, 5 => 0x340801ae8401e0902c0001a38020401e09130160000d020701e09180b00b00014a041a040e0401e0980042c1a1c0803c121502c0006808068103810078160003c068103810078249700006810380f048c02a0580003470040e040123702c001ba08068103810078160000d0e0401e090a816e300040834081c078240a1280000052040e0401e091638001a04a7070200f048160017004034081c0803c0b00000034081e0e03c12057
  | 8, 1, 6 => 0xc40d02070200f02b800081cb90401e09160160000d320103810030240b00014834081c0803c1226800034081c08050121502c0001a1c0803c12151601600000068114e1c078240ae000003536040e0401e0570003470040e3c81e0902c0001aba024103810048160010b0681038100a0240b00006bcc081c0803c1205800034081c078244c05094002160d15810381007816000044b870200f048b00b000000201a04008401e057
  | 8, 1, 7 => 0x34081c0801812054b40001a040e0041e091801600000020702006048b00ae001483409040e0401e098000001a1c078242aae02b80000000681038160781580029068100210078240b000068103810078258405800010381007824580536c000000d02218200f04815c00ba02070200f048b00b0008f0201a040e0401e05800034081c08050122c02c0001a04820701e090284a0000806810395d0803c0b000068ac081c0803c58058
  | 8, 1, 8 => 0x3456040e004200f02c00000040e040800916015c000006810641c0803c0ae0000034081e0083c1205700036cc38020701e0902c001a6040e0401e09160160010b06811aa10078240b000068700210078242a05800036e6040e0401e0902c001020d020702006048160000d1e810380f048c00b000148201a040e0401e05800034084d0e0401e0902c0001a043b070200f04816000c40681038100a0240b0000403408350e0401e058
  | 8, 1, 9 => 0x42c081c0803c122c02c000000d02070280918015c000d0e560200f048540b0000003456040e03c6005700036ac040e0401e0902c0001a040803c1226ba0160000d020702014178240b000068f4081c080501205800034563d02070200f02c0001a040e1cc1e091801600000068701e09180540ae00068103810030244c058000347a1c0803c121502c0001b3402070200f048160000d0207002100a0240b0001483470040e0401e098
  | 8, 1, 10 => 0xf01a04008401e0902c000000d1581038100a015c0081068103810118240b0001a03470040e03c12058005d41a040e0401e0902c0001a040e1cc20140481600000068702014048540ae0006812b41c080501205800010381007824594802c000000d15870200f0a815c000d15812b41c0803c0b00002070200f048545805800034084d0803c122c02c0001b5a0e0401e090a816000621a034081c0803c0b000068ac081cac0401e058
  | 8, 1, 11 => 0x3590040e0401e0902c000000d020c8021007815c00000403470040e03c0ae001a0340810078244c0580003470040e5741e0902c000000d0200420091b815c00040e040800f048b00b00002070200f04c745805800020780d02070200f02c000680d0207020091b8160000d025d83810078240b000068ac081c0803c0a4b80003470040e0400c0902c000000d1c010020f04815c000d0e0401e090a814970000693c081c0803c12058
  | 8, 1, 12 => 0xa41a38020701e0902c0001a04ae8401e091301600000020701e09180b00ae000003408bc0803c120570003408970e2bc1e0902c0001a640e0401e090a8160000006810381007a340ae000681038140782460058000f4081c0803c122c02c002ee0d02070200f04816000001e01038100782496e00000201a040e0406e0570003470bd020701e0902c000780d08870200f048160000d32010380f048c00b0000207002100782458058
  | 8, 1, 13 => 0x3456040e040280f02c000000d1e870200f049b5c00040e1cc200f048b00b00040834081c07824600580003409780e0401e0902c000001c0803c121516015c0004ad070200f048b00b0000681030010803c120580003438100a03c121502c0001a64020702014048160000d508ac081c0803c0b00002072b010078245805800036102b02070200f02c0001a64158103810078160000d02072e410078240b000000201a040803c4c057
  | 8, 1, 14 => 0x10381007824580525c0001aa902070200f048160000d020701e09180980b0000403408180e0401e058000a4680d02070200f04c000780d02071b80f048160008106870200f048540b000000340801078240a127000a41a040803c122602c00000040e040280916015c000d158103810078152d0001a034081c078240a1280000056040e0401e2c02b801480d02004200f0481600029068103810048dc0b00006870200f048540a968
  | 8, 1, 15 => 0x520806810381007b800000806810381020815c002906810395d0803c130000681038100a0244c0580003456040e0401e2602c0001af31c010380f048160000004034081c0781424e0006812081c0782460058000343810078244c1502c000009414834081c07825c00001483408010803c12e0000034081c0810012057002041a040e040280902c00148080681038100781600081068ac081c0803c0b00006b4c081c0803c12058
  | 8, 2, 0 => 0x357404008401e0902c000680d0c070200f0481600034068103810030240b0000403408970e0401e05800190081c0803c122c02c0001b7902070200f048160000d15810381007815090001e034081c08068120580003409040e040280902c000000d02070200004815c003c068e0081c078240b000068ac09040e0401e058004841a040e0401e0902c000780d02218200f048160000d82070200f048540b000068112e010803c12058
  | 8, 2, 1 => 0x42c1a04ad0701e0902c0001a3802070201404816000040e0401e09160152d0001e0340810078244c05800034702b02070200f02c0001a04ad25c200f0481600000068e0081c048dc0ae0062034081c0803c120580001038100a03c122c02c0001a380e0401e090a81600000068100210030240ae001a0f0081c0803c12058000340978008401e0902c0001a04008401e09029b60003c068103810048dc0b000000109a100782458057
  | 9, 0, 0 => 0x68103810078244c05840834081c0803c12058068103810078240a96800010381007824580570681038100a03c1205806990081c0803c12058068103810078240a4b800034081c08050120570003456040e0401e0570681038730803c12058000343810078242a05706812b41c0803c120580681039580803c1205800034081c0782460057068f4081c0803c120580681038010803c12058
  | 9, 0, 1 => 0x68112e1c0803c12058000a41a040e0401e09700034081c078240a12752034081c0803c1205806810301c0803c12058000340810078244c05700034081c080246e0570003470040e03c120571e034081c0803c1205814834081c0803c12058000201a040e0401e05706810395d0803c120580003408010803c120571a034081c0803c12058068e0081c0803c1205806812081c0803c12058
  | 9, 0, 2 => 0x681038100782458058068103810078242a05885834081c0803c1205800034081c0801812057068103810078240a6d806ae8081c0803c12058
  | 10, 0, 0 => 0x34081c0803c12057
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 58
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
  | 0, 0 => 0xfc00fc0000fff000000000000fc00000000000000fcf000000000ffffffffff0000000000000000000000000000fff000000fffffff000000000000000fff0000000000000000000000fff000000fffffff000000000000000fff000000000000ffffffffff000000fcf000000000
  | 0, 1 => 0xfc0e3e0e38000000fcff0f0f3ceefff039c036000000000000000000fff0000000fffffffff0000000000000000000000000000000000000000fc00fc0000fff000000000000fff0000000000000fcf000000000e38039c036e38e38e2ccccccb2dbfff039c036fffffffffcccccb2db
  | 0, 2 => 0xffffc0ff0fffffffd30000000000fc0fc0ff0cc00c80d3ffffffffff000ffffff0000000ffffffffffff000000fcff0f0f3cee0000000000fc0fc0ff0ff00fc0d3000fc00fc00000000000000000000000000000fff000000000000000000fc00fc0fc0fc0ff0ff00fc0f3
  | 0, 3 => 0xfc00fc0000000000000000000000fc00fc0fc0fffff0ff00fc0f3ffffffffff000fff000000000000000ffff000000fff000ffff000fc0000000000ffffff000fffffff00fc0e3e0e38000000fcf000000000fffffffffffff000ffffffffffff0000000000fff000000000000000
  | 0, 4 => 0xffffc0ff0cccccb2d3fff0000ffffff000fff0000fff030000000000e00e00e20cc00c80d3fff039c036000000000000000000fc0e3e0000000000fcff0f0000ecfff039c036000000fcf0000000000000000000fc0fffff0cc00c80d3fff039c036000000fcfc0c0c30ca
  | 0, 5 => 0xf0f0f3c00000fc63fc9ffffff0303f3f3cf35000039c036000fff000cccccb2db000fffffff000000000fffffffffe38039c036fffe38e2cfffffffdb000fc00fc0fff000000fffffff000000000000ffffffffffffffffff0000000000e00e00fe0cc00c80d3
  | 0, 6 => 0x3f1c1f1c7ffffff0300f0f0c311000039c000000fff000ffff000d80000000000fff000000cccccb200fff0000000ffffffffffffffff00fff0000000000fff000000000000e38039c036e38fffe2ccccccb2db000039c000000fff000cccc000d8fff03ff03f03f03f00f00ff03f0c
  | 0, 7 => 0xfc0e00ff0cc00c80d3fff0000000fff000fff000000000fffffffffffff000000fffffff00fffffffffffffffffff000000000000ffff000000fff000cccc000d803f001c006ffffff0300c0c082110000000fff000fff0000000fff03000fc00fc0ffffc0ff0ffffffff3
  | 0, 8 => 0xfffffffffcccccb2dbfff03ff03f000ffffff0000000ff0000000000000ffffff0000000ff000fc63fc9000000000333334d240000000000000000000fffff3c00000ffff000000000000f0f0000ecfc00380030000000fcfc0c0c30cafc0fffffff000000fcffffffffff
  | 0, 9 => 0xffffff000000000000fc0fc63fc9000000fcf333334d24000fffffff000fff000fffffffff000fc00000fc0fc0ff0ff00c80f3fff00000000000000000000000000000000000000fff000ffff000000000000000fc0fc0ff0ffffc80d3fff039c036fff000fffcccccb2db
  | 0, 10 => 0xfc0e3e0e38000000fcffffff3cee0000000000fff000000cccccb2000000000000000fc0ff00000000d30000000000fc0fc0ff0ccccc80d3ffffffffff00003f00f00000002c03f0000000ffffff030000000000000fc00fc0000000000000000000000e3e0000000fff000f0f0000ec
  | 0, 11 => 0xffffff030ffffffffffc00380030000000fcff0f0f3cca0000000000fff000000cccccb200fff039c036000000fcff0f0f3ccafff0000000fff000fcf0000000000000000000ffffff0300f0f0c311000fc00fc0000fff000ffff00000ffffffffff000000fcfc0c0c30ca
  | 0, 12 => 0xffffc0ff0cc00c80d3ffffc63ffffff000fff3333fff27000fc00fc0000fff000ff00000f0000ffff000ffffff000ffffffffcfc00000000000000fcfffff00000fff039c036ffffffffffffffffdbff8039c036000000fcf000000000fc0ffe3ff9000000fcff3f3f7dee
  | 0, 13 => 0xfff03ff03ffff000fffffffffffffff039c036fff000000cccccb2000000000000000000000000000000000fc00fc0000000000000000000fff0000000000000fcff0f0f3c00000fc00fc0000000fc0f000f00e2000ffffffffff0000000000000ff0000000000fff000000f0f0f3c00
  | 0, 14 => 0xffff000fff000fff0000fff03fff0000000fff000000000000000fffffffffffff000000000000000000fc63fc9000fff000333334d240000000000000000000ffff00000000ffff000000000000f0f0f3cecfffffff000000000fcff0f0000ecfff039c036fffffffff000000000
  | 0, 15 => 0xe00fc0ff0cc00c80d3000e3fc000000fff000fcfc000fc000fffffc9000fff000ffff34dfc000ffff000000000000ffff000ec000fc00fc0fff000000000000000fff0000000000ffffcf000000000000fffffffffffff030ffffffffffff0000000000000fcf000000000
  | 1, 0 => 0xfff039c036e38e38fefcccccb2db000ffff000000fff000000000000fff0000000000000000fffffffffe38039c036000000000000000000000fc00fc0ffffff0300f0f0c311fff0000036fff000fff0000cb203fffffff000fffffffffffff000fc000ffff000000fff000f0f0000ec
  | 1, 1 => 0xfc0c000c00c2ffffffffff00003f00f333334d2c1c7fc63fc90001c71d3000000024fff039c036fff000000fffffff000000000000000fff000000000000fff0000fff000000fffffff00003fc00000000000000fcff0f0f3c00fff039c036e38e38e2ccccccb2db
  | 1, 2 => 0xffffffffff000fff000ffff000fc000ffff000000000000000000000e38039c036fffff8ffccccccb2db000fc00fc0fffffffffffffffffffff03ff03f03f03f00f000003f0cfff03ff03f00003f00f00000000c000fffffc0000000000000000000fc00000000000ffffcf000000000
  | 1, 3 => 0xffffffffff000000fcfffffffffffc0e3e0e38000000fcffffffffee000e3e0000000000000f0f0f3cecfc0e3e0e38000000fcffffffffffe38039c036fffe38e2ccccccb2db03f0000000ffffff0300f0f0c300000ff9c000000fff000ffcc000f8e3803ff03fe38e38e2cccffcbfdf
  | 1, 4 => 0xfc00fc0fc0fc0ff0fffffc0f3e38039c036ffffffe2cfffffffdbe38039c036e38e38e2cfcfcfbedbfffe3e0e38ffffffffff0f0f3cee0000000000000000fcff0f0f3cee000fc63fc9fff000000fffffff24e38ffff036ffffffe2cfffffffff000039c000000e38000ffff000d8
  | 1, 5 => 0xfc00fc0000fc0000ff00000f0000fc00fc0000fc0ff00000000f3000fc63fc9fc0fc0ff0ff33fcdf7000fc00fc0fc0fc0ff0ff00fc0f3000fc00fc0fc0000000ff00fc000e38039c036e38e38e2ccccccb2db000fc00fc0ffffc0ff0ff00fc0f3e3f039c036ffffffe3ccccccb2db
  | 1, 6 => 0xfc00fc0ffffffff0ffffffff3fffe3e0e38000000fcff0f0f3ceefc0ffff000000000fcf000000000fff0000000ffffff000000000000fff039c036e38fffe2ccccccb2dbfc0e000e00000000fcff000f00e2e38039c036e38e38e2cffffcb2dbfff03ff03f03f03f00f000000000
  | 1, 7 => 0xfc0e3e0e38000000fcff0f0f3ceee38039c036ffffffffffffffffff0000000000ffffc0ff0000000000000ffff000000fff000ffff000fcfc0ffffe38000000fcff0f0f3ceefc0e3e0e38fff000fcffffffffee0000000000fc0fffff0000000000e38039c036fffffffffcccccb2db
  | 1, 8 => 0xfff039c036fffe38fffcccccb2dbfff039c036fffffffffcccccb2dbfff0000000fffffffff000000000ffffffffffffffffffff0f0f3ceefffffffffffff000fcffffffffee0000000000fff000fff0000fff03ffffc00fc0000000fcff000f00e2fff03ff03f03f00000000ff03f00
  | 1, 9 => 0xfc00fc0000fc0000ffff000f0000fffffff000fff000ffff000fffff03ff03f000000000000000000000fc00fc0ffffffff0ff0ffc3f3fc00000000000000fcf00000000003f1c1f1c7ffffff03000000c311000fffffff000000000ffffffffffff0000000fff000000fffffff00
  | 1, 10 => 0xfc00fc0000fc0000000000000fc0e3e0fff000000fcff0f0fffef000fc00000000fff000ff00000f0e38039c036ffffffe2ccccccb2db000ffffffffff000000fffffffff0000000000000000000fffffff00000fc00fc0000000000ffff00000e38039c036fffe38fffccccfffdb
  | 1, 11 => 0xfff03ff03f00003f00f00ff03f0c000fffffc0000fff000ffff000fcfffffff036fffffffffffffcb2ff000fc00fc0fc0fc0ff0000000000ffffffffff000000fcff0f0f3cee0000000000ffffffff0000000000fffe3e0fff000000fcff0f0f3ceefc00000000000000fcf000000000
  | 1, 12 => 0xfc00fc0000000fc0f0f0f3ce2e380000000fffe38e2cff00fc0d3fff039c036000ffffff0000000dbe38039c036fffe38e2cfffffffdbfffe3fce3effffffffffcfcfbefffff03ff03fe38e3fe2fcccccb2df0001c1f000ffffff0000f0f0c310fff03ff03f00000000f00f003c0c
  | 1, 13 => 0xfffe3e0fff000000ffff0f0f3cef0000000000000000000fffffffff0000000000000fff000000000000000fc00fc0fc0fffff0fffffc0ff000fc00fc0fffffffffff00fc0f3ffffc00fc0000000000000000000000fc63fc9000000000000000024ff8039c036e38ffffefcccccb2db
  | 1, 14 => 0xe38039c036ff8fffffccccccb2db000fc00fc0000000fc0000000000e38039c036000000e0cf0f0f3ccae38039c036ffffffe3ccfcfcf3db000fffffc0ffffffff0fffffffff000fc00000000fc0000ffff000f0fff03ff03f00003f00000ff0000ce38039c036e38ffffffcccccb2ff
  | 1, 15 => 0xe38039c036fffe38e2cccccfffdb03f00001c7ffffff0300f0f0c311fff0000e38fff000fff0000f3c02fff039c036fffe38e2cfffffffdbfc00000000000000fcf00000000003f1c1f1c7ffffff0300f0f0c311fff039c036000fff000cccc000d8000e3e0e00000000fc0f0f0f3cee
  | 2, 0 => 0x39c000fc0e38e20fffffc0dbfc0e000e00000000fcff0f0f3ce2000fc00fc0fc0fc0ff0ffffffff3fc0ffffe38000ffffcffffff3cfe000fc00fc0ffffc0ff0ffffffff3fff039c03fe3fe38e2fcccccbfdb000fc00fc0ffffc0fffff00ffff30000000000000000000f0f0f3c00
  | 2, 1 => 0xffffff030000000000000fc00000000fff000ffff000f0000fffffff000fff000ffff000fc000fc00fc0ffffffff0ff00fc0f3ffffc00fc0fffffffffff00fc0f3e38039c036000e38000ffff000d80000000000fff000000ffffffffffffffffffffffe38e2cfffffffdb
  | 2, 2 => 0xfc0e3ffe3f000000fcff0fff3fee0000000000000fff000000000000fff03ff03f03f00000f00ff03f0cfff0000fc0fff000fff0000fc003e38039c036e38e38e2cfffffffdbfc00000000000000fcf00000000003f1c1f000ffffff0300f0f00010fff039c036fffffffffffffcb2db
  | 2, 3 => 0xfff0000fff000000fff000000003fffffffffffffffffffcccccb2dbffffffffff000000000fffffffff000fffffff000000000000000000fff039c036e38ffffffcccccb2dbfc00000000000000fcf000000000ff8039c036fffe38fefcccccb2dbfc00000000fc0ffffff000000000
  | 2, 4 => 0xffffffffff000000fcffffff3cee000039c000fc0fffff0ccccc80db000039c036000000000fffffffdbe38039c036e38fffe2cffffcb2ff000fc00fc0ffffc0ff0ffccff2f3e38039c036fffe38e2c000000000ffffc00fc0fffffffffffffffff3000ffff000000fff000fffff3cfc
  | 2, 5 => 0xfc0ffe0ff8000000fcff0f0f3ceefff039c03603f03f00f00cc032081c7fc63fc90001c71d3333334d24000ffff000000fff000fffffffffffffc63fc9fffffffff000000024000fc00fc0000000000ff00fc0f3ff8e3fce3e000000fcff0f0f3ceefc0fffffff000000fcff0f0f3cee
  | 2, 6 => 0xfff0000000fff000fff0000fff00fffe3fce3e000000fcff0f0f3cee000fc00fc0ffffc0ff0ff00ffff3ffffffffffffffc0ff0ffffffff3fff039c036fffe38e2ccccccb2dbfc0fffffff000000fcff0f0f3cfffff0000ffffff000fff0000fff03000fc00fc0fc0fc0ff0fffffffff
  | 2, 7 => 0xffffff0000000ffe380000000fffe38e2c0000000000000000fff0000000000000fff03000fc00fc0ffffc0ff0000000000e38039c036e38e38e2cfffffffff000fc00fc0fc0ffffffff00fc0ff03f1c1f1c7ffffff030000000000ffffffffffffffff030000000000
  | 2, 8 => 0xffff03f000fff000ffff03ffc000ffff1c7000fff000ffff0c3fdfff03ff03ffff000000fffffff00000fc00fc0fc0fc0ff0fff0ffcf3ffffffffff000ffffff000000000000ffff000000fff000ffffffffcfff0000ffffff000fff0000000000001c1f1c7ffffff0300f0f0c311
  | 2, 9 => 0x3f1c1f1c7000fff030000000011ffffffffff000ffffcffffff3cfefc0ffffe38000000fcffffff3cfe000fffffff0000000000000000ff000fc00fc0fff000fc0fffffffe203f1c001c0ffffff0300f000c011000fffffff000000000fffffffff000ffff000000000000ffff000fc
  | 2, 10 => 0xfc0e3e0e38fff000fcff0f0f3cee0000000000fffffffff000000000fff0000000fffffffffffff00000fff000003f03f00000f000003f0000003ff03f00000000000ff03f0cfc0ffffe38fffffffcfffffffffefc0ffffff8fc0ffffffffffffcfffff0000000000ffffff000000000
  | 2, 11 => 0xffffffffc0ffffffffffffffc0ffe38ff9cff6fffff8ffcffffffffbfc0ffe0ff8fc0fc0ffffff0ffcff0000000000fff000000fffffff00fffffffffffc0fc0ffffff0ffcff000fffffc0fc0fffff0fffffc0ff0001c1f1c70000000000f0f0c311fffffffffffc0fc0ff0ff00fc0f3
  | 2, 12 => 0x3f00001c7fff00003000000c301fc0ffe0ff8ffffc0ffffffffffff000ffff000000fff0000000000fcfffe3e0e38ffffffffffffffffeeffffffffff000000000ffff00000fffffffffffffffffffff00fc0f3fffffffffffffffffffffff000fcfffffffe38ffffffffffffff3cfe
  | 2, 13 => 0xfffffff000fffffffffffffffffcfff0000fff000000000000000000000ffff000fff000000fffffff000000000000000fff000ffff000fcfffffff000000fff000ffff000fcfc00000000fff000fcf000000000ff8e3fce3efffe38fefffffffffffffffff000fffffffff000000000
  | 2, 14 => 0xfffffe0ff8ffffffffffff0ffcfffffffffffffc0fffff0fffffc0ffffffffffffffffffffffffffff000000000000fff0000000000fff00000ffff000ffffff000ffff000fc000ffffffffc0fc0ff0fffffffffffffffffff000000000000000000fffff9cff6fffffffffffccff2fb
  | 2, 15 => 0xffffffffffffffff000ffffffffcfc0e3e0e38000ffffcff0f0f3cee
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6dbfed6fd2d92fffb75ff55ac0fffc08240800249249fcf50505146cffffffffff924924930aaaaaeb9392449294adfff49248afffffff006dbb6d6b52d92fffb75dd55880ffb6dfdadffffffd92dbafffffff934929252000492fff24555550006cffffffffffb6db6dffffafafffff
  | 0, 1 => 0xfc0e3e0e38249249fcff0f0f3ceefffb7deb7692492493088888a293fff9252900fffffffff55555146c249b484b52900900930880088093ffffffffffdb6fffb75ffffaebfffff9252900b6db6dfff50505146ce38279c276e38e38e2ccccccb2dbfffb7deb76fffffffffdddddb6ff
  | 0, 2 => 0xb6dfdadfffffffd2ffaffffffff3249b484b52fc0fc0ff0dd00d80f36dbb6d6b52000b6db750000000ffffffffffffb6db6dffffafafffff249fc84fd2fc0fc0ff0ff00fc0f3249fc84fd2900900930aa00ac09392449294adfff49248afffffff00249fc84fd2fc0fc0ff0ff00fc0f3
  | 0, 3 => 0xb6dfdadfff924900930aaaaaeb936dbfed6fd2fd2fffff5ff55fc0ffffffffffffdb6fffb75ffffaebff492ffff000492fff245ffff000fcdb6db7b4adffffff6cffffffff6cfc0e3e0e38249249fcff0f0f3ceeb6d6dadfffb6d000dbaaaaafff939240000000fff49248a555551400
  | 0, 4 => 0xb6db58cb76ffffd2ffadddddb6f3b6d0000fffb6d000dba0000fff03249b484b52f00f00f30cc00c80d3ffffffffff924924930aaaaaeb93fc0e3e0800249249fcff0f0514ecfffb7deb76b6db6dfffd8d8db6ff6dbb6d6b52fd2fffff5dd55d80fffffb7deb76b6db6dfffd8d8db6ff
  | 0, 5 => 0x92449294adb6d00048afafafff000004821489492492000272724900492b7de276492fff245dddd8a2ff0006dad6ff000000000aaaaaeb93f3c6fbd6fffffebaeaefffffffdbb6dfdadffffffd92dbafffffff9300000000006db6db6cf55555146c249b484b52f40f40ff0dc00d80f3
  | 0, 6 => 0x3f1c1f1c7db6db60300f0f0c311492ffff000492fff245ffff000fc9240108024fff49248adddddb600fffdb7bdadffffffffffffffff6cfff9252900db6fffb7555550006cebab7de276ebafffe6dddddcb2ff492b7de000492fff245dddd000fcdb6037b02d03f03f00f00ff03f0c
  | 0, 7 => 0x2492484b52f40e00fb0cc00d80d3b6d0000900b6d000dba000051400fffffffffffffdb6dbafffffff93ffffffffffffffffffffffffffff492ffff000492fff245ffff000fc03f141e146db6db60300d0d0821149292526ff492fff2455555aeb6fb6dfdadfffffffd2ffaffffffff3
  | 0, 8 => 0x249b484b52fdbfdbfffdd55d94ff492025200000026d24500000006c92449294ad924249245aaaaaeb6c000482148900000000022222490092449294adfff49248afffffff00492ffff000000b6d245fafa000fcfc0a3c0a30249249fcfd0d0d34eefc0efedeff249249fcffafafffff
  | 0, 9 => 0xdb69252000ffffff6cf55555146cfc0ca61c89249249fcf727275d6c492ffff6ff492fff245ffffaebff249fc84b52fc0fc0ff0ff00d80f3fff9252900924924930000000000492db7b000492fff245ffff0006c249fdadb52fd2fd2ff0ffffd80f3b6d258cb76b6d000dba8888db693
  | 0, 10 => 0xfc0ebe9e386db6dbfcffffff3ceeb6db58cb76fffd92dbadddddb693249b484b52000b40b700000000f3249b58cb52fd2fd2ff0ddddd80f3492025200000002d00500000000c03f1012100db6db6030050500000ffffffffff924924930aaaaaeb93492f3f2000492fff245f5f5000ec
  | 0, 11 => 0x492492000050500000fc0e3e0e38249249fcff0f0f3cee92449294adfff49248afffffff00ffffffffffb6db6dffffafaffffffff9252900fffffffff55555146c00000000004924920000505000006dbfffffd2d92fffb75ffffac0ffffffffffffb6db6dffffafafffff
  | 0, 12 => 0xb6db484b52ffffd2ffadd55d94f3b6d4821fffb6d000dba2222fff036dbfed6fd2d92fffb75ff55ac0ffdb6ffff4adffffff6cfffffffffcfc0cb698006db6dbfcfffff5146cffffffffffffffffffffffffffffffceffdeffb6da69feffafaffffffc0ebe1eb9249249fcff2f2f7dee
  | 0, 13 => 0x924012902d26d00048a00aa53f00fffb7deb76fffdb6dbadddddb69392449294ad924000000aaaaaeb006dbfed6fd2900924930aa00ac093fffdb7bdadb6db6dffffafafff6c249fc84fd2b40b40ff0fa00fc0f39242484252fff49248a55555149392449294adfff49248afffffff00
  | 0, 14 => 0x492ffff00024992448aaaaa51490fff9252900fffdb6dba555551400fffffffffffffdb6dbafffffff93492da73489492fff24577772496c0004929000492492000ffff00000db6ffff4adb6db6d6cffafaffffcfffffff900b6db6dffffafa514fcffffffffffffffffffffffffffff
  | 0, 15 => 0x249b484b52e00f40f70cc00c80f3492f7fe000492fff245fdfd000fc492ffff489492fff245ffff249fc492ffff000492fff245ffff000fcb6dfc84fd2fffd92dbaff55fd493fff9252900fffffffff55555146c0006dad6ff492492000afafaeb93fff9252900fffffffff55555146c
  | 1, 0 => 0xfffb7deb76f7df7dfffdcdcdb6ff492ffff000492fff245ffff000fcfff9252900924924930000000000f3c6fbd6ff924820820aaaaaeb93249fc84fd2d92d92930af05ac093b6d0000b76b6d000dba0000db603fffffff900fffffffffffff514fc492ffff000492fff245ffff000fc
  | 1, 1 => 0x249b484b52b40b40ff0d800d80f34924a7348900002d00522222490c0c39042900000145151000000024fffffffffffffdb6dbafffffff93db6db7b4addb6fff245ffffaeb6c2494929b52492492930ffff00003fc0c360c28249249fcff0f0f3c6cfffb7deb76f3cf3cf3ccccccb2db
  | 1, 2 => 0xffffffffffdb6fffb75ffffaebff492ffff000000924000aaaa00090f7db79cb76fffffaffedddddb6fb249fc84fd2fdbfdbfffff55fd4ffdb6025202d02d02d00f000003f0c492025200000002d00500000000cffffffffff924924930aaaaaeb93fd292528006dbffffcf55555146c
  | 1, 3 => 0xffffffffffb6db6dffffafaffffffc0ebe9ebd249249fcffafafffeed80e3e04282492496cff0f0f3cecfc0e3e0e38249249fcff0f0f3ceef3c279c276fffebaeaedddddb6db03f181b185db6db60300f0f0c300492ffde000492fff245ffdd000fce3827bd27fe38e38e2ccceecbbdb
  | 1, 4 => 0x249fdadfd2fd2fd2ff0fffffc0f3fbeffff6ffffffffeefffffffffff3c6fbd6fff7de38eaefefefffdbffff3f2f38ffffffffff5f5f3cee00000000002492496cf50505146c92449294adfff49248afffffff00fbeffff6ffffffffeeffffffffff4106fbd000492eba204ffff000d8
  | 1, 5 => 0x249fc84fd2d80fc0b70ff00ac0f3249b484b52000b40b700000000f3249fca5fdbfc0fc0ff0ff22fc9f3b6dfdadffffe4fc0ff0ffaafebf3249fc84fd2fc0d80db0ff00fc093f3c6fbd6fff3ce38e2ceeeeefbdbb6dfc84fd2ffffd2ffaff55fd4f3e3f379e376fbefbee3ccdcdcb2db
  | 1, 6 => 0xffffffffffffffffffffffffffffffff3f2f38b6db6dffff0f0f3ceefd2ffff800249b6dfcffafa514fcfff9252900fffffffff55555146cfffb7deb76fbeffff7dddddcb2fffc0e2c0e10249249fcff050f14eee386fbd276ebaebae2cffffcb2dbdb6037b02d03f03f00f00ff03f0c
  | 1, 7 => 0xfe4ebe9ebdb6d249fcffafafffeee38279c276efbefbeefdddddb6ffb6d9000900ffffd2ffa555551460db6ffff4addb6fff245ffffaebfcfd2ffffe38249b6dfcffafaf3cfefe4ebe9ebdfff6dbfcffffffffee6db9252900fd2fffff555555006ce38279c276efbefbeefdddddb6ff
  | 1, 8 => 0xf7d279cb76f7de38fbeccccdb6dbfffffffffffffffffffffffffffffffdb7bdadffffffffffffffff6cffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000024900048a000051400ffffed6fd2b6db6dffffa50fd4ffdb6037b02d03f03600a00ff03f00
  | 1, 9 => 0xb6dfdadfffdb6fd2b70ffffaebf3492ffff252492fff245ffff000ffdb6037b02d02402400000aa02b00249fc84fd2fd2fd2ff0ff05fc0f3fe48240800b6d249fcf50505146c03f14161c792492403000000c3110002484252000000000000000093fffdb7bdadfffdb6dbafffffff00
  | 1, 10 => 0x249fc84fd2d80fc0b70ff00ac0f3fc0e3e0eff249249fcff0f0fffef492fed6000492fff245ff55000fcfbeb7de276ffffffeefdddddb6ff9246dad6fffff49248afffffff9300049294ad000000000aaaaaeb00249fdadfd2d92d92930ffffac093e38279c276e79e38eaeccccdb6db
  | 1, 11 => 0x492037b02d00002d00500aa02b0cffffffffffdb6fffb75ffffaebfffffffffb76fffffffffffffdb6ff249fc84fd2fc0fc0ff0ff00fc0f3fdbf7f6f7a249b6dffff0f0f3cfffff9252900fffffffff55555146cfede3e0fffb6d249ffff0f0fffeffe4cb69cadb6d249fcffafafff6c
  | 1, 12 => 0xb6dfdadfffb6db40ffafafaffff3f3c6e946d2fffebaeaeff55fd4db6dbb6d6b52000b6db750000000ffe38279c276efbebaeaedddddb6dbffff7fef7effffffffffdfdfbeffeba27de276e38e3de2dcccccb2df0361c1f085db6db60000f0f0c310db6037b02d02d02d00f00fa03f0c
  | 1, 13 => 0xfc9e3e0f7a249249ffff0f0f3cef0000000000000000000000000000db69252000db6fff24555550006c249fc84fd2fd2fdbff5ff55fc0ff249fc84fd2fdbfdbfffff55fd4ffffffffffff924924930aaaaaeb930000000000000000000000000000ffab7dea76efbffffefdddddb6ff
  | 1, 14 => 0xefbb7deb76ffafffffddddddb2ff249fc84fd2b40b40ff0fa00fc0f3f3c6fbd6ffb6da28eaefafafffdbe38279c276ebaebae2ccdcdcb2dbffffffffffffffffffffffffffff000fdad000492fd2240ffff000f0db6037b02d03603f00500ff02b0ce38279c276e38e79e6dcccccb2ff
  | 1, 15 => 0xf3c279c6fff7de38eaeccccfffdb02d00001c7db649203005050c301b6d0000f38b6d000dba0000f3c02ffffffffffffffbefbefffffffdbfc082408006db6dbfcf55555146c01b1416142492db6030050500011fffb7deb76db6fffb75dddd8a2fffc0e3e0e38249249fcff0f0f3cee
  | 2, 0 => 0x6186fbd6d2fd2ebaea4fffffc0dbfc0e3e0e38249249fcff0f0f3cee249fdadffffc0fc0ff0ffaafebf3fd2ffffe386dbffffcffffff3cfe249fc84fd2fdbfd2ffaff55fd4f3f3c279c27fe3de38e2ecccccbfdb249fc84fd2fc9fc0ffaff00fd4f3d80c3604282492496cff0f0f3c6c
  | 2, 1 => 0x492492000050500000492ffff000492fff245ffff000fc492ffff6ff492fff245ffffaebffffffed6fd2fffffffffff55fd4ffffffed6fd2fffffffffff55fd4fff3c6fbd6ffdb6ebaa24ffffaebdb92449294adfff49248afffffff00ffffffffffffffbefbefffffffdb
  | 2, 2 => 0xfc0e3e9e3d249249fcff0faf3fee492db7b000492fff245ffff0006c924012902d02d00000a00aa03f00b6d0000fd2b6d000dba0000fd403e386fbd6ffe38e38e2ceeeeefbdbfd29252800249b6dfcf50505146c03f1c1f100db6db60300f0f00010fffffffb76fffffffffffffdb6ff
  | 2, 3 => 0x2490000b52000000930000000003ffffffffffffffffffffffffffffffffffffff924924930aaaaaeb930006dad6ff000000000aaaaaeb93efbb7deb76e38f7df7dcccccb2fffc0c360c28249249fcff0f0f3c6cffca7dca76fffefbfefdddddb6fffdb9252900fdbffffff55555146c
  | 2, 4 => 0xffffffffffffffffffffffffffff6dbb7deb52fd2fffff5ddddd80ff0006dad6ff000000000aaaaaeb93e38279c276ebaefbe6dddddcb2ffb6dfd8cff6ffffd2ffaffddff6f3f3c6fbd6fffffebaeaefffffffdbffffffffffffffffffffffffffffdb6ffff4adffffff6cfffffffffc
  | 2, 5 => 0xfedffedfffb6db49ffffafafffffdb6035a02403f03f00f00dd0360c0c3d863d89000145151222224924492ffff000492fff245ffff000fcfff9252900fffffffff55555146c249fc84fd2900900930aa00ac093ffceffdeffb6da69feffafaffffffc0efedeff249249fcffafafffff
  | 2, 6 => 0xb6d0000dadb6d000dba0000fff00ffff7fef7eb6db6dffff8f8fbeffb6dfc84ffffedfc0ffaff00ffff3fffffffffffffff6ffaffffffff3fffb7deb76ffffbefbedddddb6dbfc0e7e4e7a249249fcff0f0f3cff2490000b52249000dba000051403249fc84fd2fc0fc0ff0ff00fc0f3
  | 2, 7 => 0x24924500000006cf3c0210000fffebaeae55555144800000006ff0000000000000aeb03b6dfdadfffffffd2ffaffffffff3e38279c276e38e38e2ccccccb2db249fc84fd2fc0fc9ff5ff00fc0ff03f1c1f1c7db6db60300f0f0c311ffffffffffdb6db6930afafaeb93
  | 2, 8 => 0x492ffff02d492fff245ffff02bfc492ffff0c7492fff245ffff0c3fddb64b7b4adfff4b648afffffff00b6dfdadffffedfc0ffafffaffff36dbb6d6b52000b6db750000000ff492ffff4ad492fff245ffffaebfcb6d0000fffb6d000dba0000fff030000c0d0c74924920000f0f0c311
  | 2, 9 => 0x1b1416142000924030000000011fffffffffffffffffffffffffffffc0efede38249249fcffafaf3cfe0002484252000000000000000093b6dfdadfffffffd2ffaffffffff303f1c161c2db6db60300f050c0119246dad6ff924000000aaaaaeb930006dad000000000000aaaa00090
  | 2, 10 => 0xfe4e3e0e38fff6dbfcff5f5f3cee00000000006db6db6cf55555146cfffdb7b900fffffffffffff5146c924000002d02d00000a000003f00000012902d00000000000aa02b00ff6ffffebdfffffffcfffffffffefdbffffffafdbffffffffffffcff6db9252900000b6db7500000006c
  | 2, 11 => 0xffffffffd2ffffffffffffffd4fff7dffbdffffffffaffeffffffffbfc9ffe4ffafc9fc9ffffff0ffcff00000000006db49248a555551400fffffffffffedfedffffffafffff6dbfffffd2fd2fffff5fffffc0ff0000c0d0c70000000000a0a0c311fffffffffffe4fe4ff0ffaafebf3
  | 2, 12 => 0x2d00001c792400003000000c301fedffedfffffffdbffffffffffff492b6d6000000b6d2450000000fcffffbfbfbdffffffffffffffffeeffffffffffdb6db6930ffffaeb93ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff38ffffffffffffff3cfe
  | 2, 13 => 0xfffffffdadfffffffffffffffffcb6d0000fff9240009300000aeb03db6ffff4adfffdb648afffffff9000000000004926db24555550006cfffffff900db6fffb75ffff000fcfe48240800fff6dbfcf55555146cffceffdefffffefbfefffffffffffffffff900fffffffffffff514fc
  | 2, 14 => 0xffffff6ffaffffffffffff5ffcffffffffffffff6fffff5fffffebffffffffffffffffffffffffffffff92400004adb6d00048a0000fff00db6ffff000ffffff6cfffff514fc249fdadffffc0fc0ff0ffaafebf36dbb6d6b52000924930000000093fffffdeff6fffffffffffddff6ff
  | 2, 15 => 0xfffffffffffffffffffffffffffffd2f3f2e386dbffffcff5f5f3cee
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 112 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 112 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 378 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 378 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 378 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 378 then wireAt i else 0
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
  | 5 => 12
  | 6 => 149
  | 7 => 1195
  | 8 => 773
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf7f192dce2fc33e0bf0111969055c5d38c0e0d7a7cc4841079fbc7ce66a6905756ab508e2e2c7e9011f14b7a01706b73
  | 6, 0 => 0x6ff4456f6df6127969fccb7f6941764b68896c2766f1047364f7c56f64706d475eddcfe05ed28d295b0db8c45af8f0ef58c0880a57a07cf8572108ca566962e25632c31a509d04644f60c63e4f411bca4d93f6014c619fd44bfc563f4b1a9a7145fbb10c4575970f423904f140d04a8c3ce324703afeba2f3ada70e637816f2334f34482343d886f33c5a11c33ac8e1532f6877930c9ea01305562912ed93d622e6901022d8027b62aa1ed7a29115f04285562fc27bb72302526279a2301648c22d911c1214ae2e72114506e1fc67da81e8986441da8e3051d02ed5c1a8432861a5c3e8614b0e5ab0fc7c8810cfb02570c7965ed0bde99090889034a058c9ae6
  | 6, 1 => 0xe2160a55e1a06740e11f330fdef61e9cdceb5759d92db466d90cf553d87a3ee6d71b04f6d3db1b02d24e1796d1553f18ce522e14cdeaa078cd6cbb8ac9dac4e2c7b5b871c724078bc4732420c2ba794cc23b9d9bbedb2fcbbc8857c1bc259524bab43031ba401621b7b8090eb5f88fb9b1e2cf18ad014a5fac1e029eac0054b3abf443d7abd5e041ab389014a7696af4a55f79f6a4113dd7a38271c8a31f2859a2a2c74ca1b368009db780069a266f4799fbfad599efa4069820a96b96aa63b196346bed93cc1768925b8a388ee37c728b5969fb8a560a0187ee03568460d42d8081a4cc7ffbadbb79b0c5b776c3445a760007bf73609f927103981a70dd4566
  | 6, 2 => 0xfe0460d1fda77293fda1ebe6fbb26c8df67ff995f44d4f14f2e8d1eef2b1bfcef2874b5cf279ca33f10af32bf0ebe267f01c8a0aef371780eca4063aec6b20b1ec4dd034ea94f0cae43fbd8be3080233e27369a8
  | 7, 0 => 0xed0b87e0e9dc66a0e7c53330e4427690e413e380e262e370da8d0900cde70a10c7978070c6102920c51f0e90c0f1ef80bffd5c00bcbc8620bab3c220b6c7e5f0ad0f4b90abee11f0998f67109717e68095ced4b08ff05a5085d631f080ed28007b3f6a5079d593f079c6dbe07778738076ca8b50703f3cf06702c4b06158fb405f4b6be0593684105778125056b3734053fd1390538722e052b320004fa501804cea11f04c274a204bc7839046c56c70439375004330b8f03bc41f303b66013037b898702d6b59702b1e7b602af43b602a5da070285c8da0265191802225ac90218019b01e7b0e201c0a2e700e7463600e34541005a07ef002483ea00246ee5
  | 7, 1 => 0x1bf5e1041b8667f21b1e650d1b0398801abab8251a8ed1bd1a8af6b41a303e9419fed26a19f698881946ae231939f47c1931313f1910df2a190d62d618c30b6f18a01e0d187b8d331874ded018696a681823ad111815c0da18043d5a175808f01749f11a170de065166259e6166030cc163e723d1626f008158a5a4a1545a5461536f5a0152e33751524509815230a3914a557e014a4e7c014a27132149189b61467593813b644a21381e6ae137d159a13525e1412e3be4f12dfbd1b1297dbf812373fbc122a5076120d0f3e1145afce1145213711279cb41101aadf10c2f5051099bed0105286ac0fd4a5750f9bb3750f944e600f6354fd0efaac110ee2c097
  | 7, 2 => 0x27b7cc6d2757f5d62746afd727240e7a2706ceb126eb0ba526cf67d326897c5b2605cd0d25ddddd225c807b925be996725b8ea7e25771f2b251ff9a024dfa62b24d1ae5b24bed15324a7126b2490f63623dc85f723d89a0722ee679722e7075722cbbd5722a62f72227a02d9227764612273fc40226f8be6226f297822485010221cbacf21bd9baf21811b9d214186472116864820d7c66920c67a9d20bfad6f208cfc252086e9f0205b4efb202c095d2022bf7d2014f6c61fbbfa2b1f989a2d1f732c101f4709081f3d62c71e502afe1e15127d1df2033f1dd69aee1d9922031d74b63d1cd68fb91cbc460c1caf01861cadccc41c98c68b1c71e4881c1b4f21
  | 7, 3 => 0x35d2ac5935c4d8d835bba96635a094a8357a787a34fe19b334c7b0343482b84e344473dd338ca333336560ba32efd1de32df77913269850132607e9c3240518a31aae3a5316ec9ce30e893b330c9ea0130be633530ba657c308333003052d7e030166e862fa1bc442f890e292f30353c2ec33b582ebffb4f2e8bd2fe2e5863012e44bd4a2e2f91cb2e2d98992d8598e42d62ead42ce16d0d2cd9ad822cd3970b2cbc7aba2c5b9b5e2c51abec2c0bc31d2be83dee2b6c5b482b4fb9e82b41ce8e2b03cfe62aee3edf2ad287a52a97ccdf29acf0892993a3d4295b6156295b28de2931c029292c163828ea922228aa420228a985ec28727a44283e12892822d25f
  | 7, 4 => 0x446036eb4434ab20441b814544019ca943c02be1434ed34742a3cf6d426a403242671da64255a6e04238d4a841c54ad941c1df4a41aeb76041add908412a71bb4128b85840f764a3407c8821402e194f402224163fcb9ac73f9cedd33f61959f3f0ca2f23f0b15ba3ed82e5f3ec585cf3eb2e1db3e812df43e14c40d3e0109173dc4c6ca3d76b57e3d4349033c766e513c323fe83be1c4953bdb04733bc25cb53bbfd1513b8dcaae3b53affe3acbdbe63ab1f0823a9d51493a61730f3a3594ac3a13611739f0f12a39c351b3398eef70393e297538e0a8253887afd2386bca8c385310873823a33e37ffac0337fb6b5036e9b4de36e8ccfd36b4cd4d3652973f
  | 7, 5 => 0x53da5f2753b26fec53a12839537f73c4536a91e2533c5098531d9966522f72ed51f84f4f51f7db0251f7152151d60f31515f634651413f6d513ee17650ffbcde505c8c795025c54b5000f1064ff47d504feff19d4fecd8164fc893494f7b1cf74eddeff44ea8df604e50438c4e062f8e4e04f6154deb8f024de93e584de488b34d7ce0cc4d3320ad4cdeec904cafc42b4c940c4e4c350c634c1ae8d34c0247bc4bda97b44b730a184b4d97c54abd17144aa582d64a50ca2949dd75b7495d7fa1495a959749485ef2492d725748f2f72748be4be2482c689d47bb4e754763d51246a3a0ee46170da545c7f05645639814450a304244f1bd3d44a83e89448f31c9
  | 7, 6 => 0x615a5d3760c4197060c1d9315fe2f2035fbbd8205f7e12cc5f57bf115f2c42f95ef28c9d5ece81bf5ec9502f5e21f32a5e087dba5e0501665ddd122b5da550395d448e255d2738d75cdf81185c19f3645c0423e55be9bf4c5bc1c96e5b680f785b4549cd5b3480da5b30b8b05ae63bb05ac5f2ec5a3f1ea55a30249f5a25d2055a1bef2859fde2ca595449c5594ea54058cf9cea58a719bf585f81d55821f3d65810bbf357e148c157b36da4578522c3572fbaf857070c4f56fc613d56f9ffcb56b5173b56b3e7e056764bea56650c99563cbfc755e5f96d55d15a34555b078654ab2a7e548765b65476faa35463fdb55442c4755422d80d541c01f053e2c529
  | 7, 7 => 0x718e10147123656170f0696570dfdc7e70abd6ca7090f0a770833a4e706ad860706079156fe18a426fb99b076f73b4f66efd7be16eccc5766e52c76e6e295eb96d33b51a6c7766d76c6b5af16c534f446bfb4b7e6b7f01cc6b24d4e16ad57c626ab5e7476a5d6d8d69d744bb6974e56669031bbb68e3348068c920746889e0736861f12767f50e0767f421bd679e92206789532e6770f19467506bad6748e19f67480a98673ef01566c3d7ae66b53a3f665459e0662ec624651a5e0d64fa224264e4a61b64d6b0c464d2b61a645dfd35645d12ab6401096263e0daa3634a31a66348e7fa62fb681962e9a1cf62d1bbfe62ccf2c4624bcccb62165f8061b2090b
  | 7, 8 => 0x7e36f1407e1641fe7e0913087ded75287deab6337ddef6827dcb54507d7fd5b67d3b79e17d0d2faf7caee35a7c8e66227c7a88b57c2253c97bf5e21c7be23a397ba4ee717b7aa7d67b4e07a07b2246947afdcd527acfe91f7a64ef557a642e467a33cbf27a2e16c27a07cc4679fe75a07984b056796f77757929a61479241d7178cfeaa478c5d11c78bfda4378af36c178860f8277cacf2077805b8c772f27b176dcffa0768628ac7664c19b7614848275ab53c2758df98c7567283f754a76b374d6c805746f70fc744c28c073eb9fbf73a2ad457352e457734b23777336e6137318b350731551ac7296b3387263c3e372562a0c72378e6172226be5719afeef
  | 7, 9 => 0x8a6c67b38a36db318a344baf89c0fb4e89a81592899439818986d059897e9e5c8961623c89553a8889187f7188f93b3988718ff1883a1e28881bae0987f5ddf087ef607b87c8eeca875da9ec8739ef8786a5779886a4b7d68698f625868ac88b867d885d867a8758864f6fe9864a1761861c2e0f86117be185ef033384e0a4b384948c63846c584a846045eb8422344c841b593183bdb7d78395fa128386b1e2836a57f882f8a7a782bc655a829bc4ac82649a20823ae79381c22b92817ed132816145a28159c9f080c26a0880b9fb4580b988578096d1e38055fccb7ffa9d427fbbfeb07fa2c0f47f7890767f16c98d7ebd748f7e9f91a07e8f65687e5e499c
  | 7, 10 => 0x997744559964da9a993a6305991a769d98ede31198c5d58398aa0e7c9898c6c99852573a980bffed97bb0c7997acbdb1979656a2974977809725890996e4dc7b96c78a57963638b99615072495cb81c595c8b3d79598196695962b73951c9cb293dbdd18937bc7e4933652cc92b8edad9254013c919a97cf91594fe8913fc5b29127c9dc9126fbd29113a2ba90faa97290dcb83e9063591e9013cffa9004c8ca8fe4f7088fd09c778f9ae3e38f967dc68f58542e8f212ce38f0716dc8eef412e8ead077f8e756af48e6aeefe8e51afca8dc6d0338d906a3a8d6c3d408d2a907c8d0962348c0003358ba4d5568b8c1a448b7232308b2c5d868b00c48f8ab73a93
  | 7, 11 => 0xa76d6ab2a76b286fa7699ab9a6563c48a651fbc7a637c91aa616e4bfa60c64d3a5efcd55a5b7b460a56f79faa52edc54a4b191baa4a026aea4921b44a48b8775a452839da3c6529da38d4fcea323c780a2d4b0bba2b7fc6fa2123d2ba1ca1c46a17cfcbda17419bfa11fb591a0a7792fa073543ca06b4552a02c1f6a9ff356169fd19a899f6208409f473ef19ef5815a9ef1b5419ee8402f9ecfa8da9e28e6169dede79d9dbfc3e49d693aad9d5e80fc9d577f529d1992669d16fe069c9face29c7cc1539c5cfa4a9c2759889c1426b59bf35a899beccdd89b9cd6d09b9919d19b4c6b099b11dea19b0e5f319a6649e79a44d56399d39a8b99a3ea32998be164
  | 7, 12 => 0xb5a4d64fb58e7cbeb57b861fb578de4eb574d8fab5582c3eb5371cfab525092eb51f3e1ab4ed7f16b4b13997b48598e4b47a15a8b398956eb363f10bb350a29bb2df2d80b2b73e45b29efa65b16a41a4b14e0abcb10fec96b0e010e0b0c05a58b0420868b032b5edb0040d53afd64d8faf750a15aedc33f9aeac7f4fae98a93cae66b588ae30b330adc0bf04adb2e3d5adadf1bbada54cd5ad78068bad4d2290ad17eb54acf5c393acc4bd5cacbeb1a5ac67b006ac590283ac393ab1ac1afb15aba21d90ab8d39dcab4a57d0ab1e6490aa95e791aa85986ba9de97f6a9430d46a8f94be6a8cdcb30a84df81ca84c7657a82b1c4ca808d281a7f7c580a7df69cc
  | 7, 13 => 0xc11df124c10ff2eac0f11e14c0c41093c0b8bcd5c0ad224fc09c8d01c05b82abc03e47a5c03691f8bfe9d392bfd91259bfa50e46bf40bc43be7605d9bdc78934bdb777b3bda6d551bd8f8998bd816734bd67066dbd343ab3bd26e0acbcec123fbcb8b0f6bcb499b3bcaeb2babc9c0c5fbc819999bc40f28bbc21c0afbc1796e1bbefa7a6bbc3745abb9b624dbace1b3bba700658ba181eb7ba0ae387b9fc4fa0b9b0e6b0b9a197a3b9042b79b8f8d12bb89a4bd5b88be143b82e84a3b7d46b43b7a1f54db777c4cfb75b6273b7599c14b754e947b739b4d9b72f2cf1b71603e4b710088cb6bd53e4b6a008e4b69bac16b665f7e0b6348951b5cf44b6b5b8f130
  | 7, 14 => 0xcf1008b0cefcf6b9ce9ae0cdce860bb7ce2a00c4ce26e2a9ce143b7dcdf784aecde82ec6cd955fcccd679067cd413f46cd3d5fe9ccf2f9cfccc34049cc6437cccc57ed5fcc3a02f7cbc5e90bcb82671bcb761153cb7526edcb6777e5cb0790c2cab00f5dc96dabebc9544dabc893cc48c86edb21c861f688c7696402c74bd66fc71ad989c6db6c58c6ac3bd8c61e73d1c5c6048cc5ba0898c55a2a10c51eeedcc4fbddbbc4f17584c4a1cf13c49fb601c4658103c3e9993ec3418c63c33cdb6cc3376a2fc31e5a8dc30144a4c2cd0c77c2aac395c295c503c24e5a2fc244f79fc219e298c1ef4465c1e6d52bc1cf7eedc1ae50e5c1878328c18604b2c1609695
  | 7, 15 => 0xdb57c61adb126aabdaa0fb9dda0dc70ed9e22a7dd9bea2ced9521e35d90dbaecd8c02ba6d8ab8c6dd888c4b4d881a9b8d860e58bd83d9c09d7c9d0fdd7bdf7b7d7b8170dd74b9fccd73c3b8fd72631afd723b091d701831cd6d19409d6cee20ad6cdde00d633f60ad632cc66d61e9a62d6193a7dd613055dd5dd649bd572e472d4f9c91cd4ae4d3fd48e1c56d43d7296d42cda16d411b917d3eaf761d3eace02d3c5372bd3bef083d39c51fed3984e2ad3628d8ed2d081b0d28a48fcd2814610d260198fd17678aed168923cd16579d2d15c95a3d14c61b5d146d3add0f9b3c2d0dc7e4fd0be8a52d0a0c5b1d05e2ec6d04278c0d02833bacfb91ec9cf9b8940
  | 7, 16 => 0xe989b9d4e95de944e8f1bc24e8d49d57e8bdf12de8b96856e88dc7cce878a723e776ca17e75d9edee73c13c8e668c321e5ffc96de574d706e56d3d5be55f3bdfe528c86ce523c675e45a5298e4205b86e3d9d697e3d48edae35afae6e32084a6e2e238b9e2bad37ce2225662e1df7134e1d7d1d1e1b70465e1a96f2de17f25fde13de105e119059ee10e2e7de0f8803fe0d06929e0c3e70de06ca96de02ea024e0277a65e0183b01e00806dadff0c459dfc005fcdf71e8a8df358e02df2f56a6dedefa8ade98d7abde6f68a2de495e59ddf1c139dda7b50cdd251c3fdd1950dedc9f5b07dc8abbcedc71d6f2dc2f9540dc185a64dc16dd87dbef145fdb8b9fa6
  | 7, 17 => 0xf6b3afe9f6819ca5f665e77af64e6eebf64e45d9f5ef83e5f5cfbdb3f5cda1f4f59009adf53df61cf4d3bca8f494a606f44badfaf43e127df3f424f1f3e90995f3d228a1f3cf99bdf373ac82f2d5091bf2a5904bf27cd53cf270447af264f621f254bf74f25056e8f23a131df1ff60e9f1bd2ebdf1b65035f1558e16f1116d86f10f8f43f0f52b22f0efa983f0e53804efa41107ef4cb20aef393e75ef2bee39ef189e53eefdf988eeaaa534ee9f484bee667abeee5ea42fee587d50ee48f986ee0f2c2aed489653ed0991efec9982bdec84cd3dec772b3eebf2933debaf91d4eb5b6847eb1eb0d8eab87239eaa6fb19ea267ae4ea010cc7e9f35729e9d7e113
  | 7, 18 => 0xffdf9f6affb09ff9ff68985bff3d0c90fee7ce0cfed01455fe2ccde8fe05eb91fde20363fd9c6aa0fd84175bfd1e2335fcef2995fc792c06fc64b55cfc38c45cfc09642efb762a92fb3c0fc5fb2c27e1faae52e8faa06856fa88a085fa529814fa0e9511f9fde3c6f9f6ba5df9dc8960f9ceb346f9b23920f986b781f93ef3d4f91d257df90d54b9f88b93dff884a177f85107b4f7ea53a7f7cbc771f7aedcd5f766e720f75ce064f6be1b59
  | 8, 0 => 0x13741cbf13172ba7127e0843121250461207000811f56dd811aa665d1134d98b1133706110fb98ac0fd78a7a0f8b0a810f3fa5900f3ad1d20f0eb80d0e5a47ce0e0815b50df8ccb50dc3730b0c773f860c6477820c0d30c80bfe0a830bb540450abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a6e173a0a4627ff0a2c15650a165c04091c8009089092cb088e2d480833f0810816e3da07db97c8077fc41e074f5184072b442106f85203069910f8068a0226068504fc05dedabf053879fc04d92638048b09aa0455b2390449746d034fb32f030b9f2e02b2e7c0029f3d0302364b0c02211b0c01dbcf08011ae94c00e34df100ddf2a30028e6e600274461
  | 8, 1 => 0x2770017727335ae8265163082629e4ba2592bbe8254a64ef24ebbc02247c3e7f2433e4f42406283b23c8f7f12386ef392337f35b22cbe4a522a83ace224ab559223364cd21bca959216a7a5e20d53b2f209f677720413c611fbbfa2b1f6c42e51f598dcd1f521a9e1f233dd11f150aab1e4a28f41dedaf2f1d6cc1251d48f2521c4f9d401c4f95081c21cf931bff427b1bfa5e071b7a5e6c1b3c369e1b23c1681afe2ed51aea0a4d1a19358c19cec221194af0fa191da05118f6971718d249fc1884162218668b0217beeb92179e92531795e897174832121674c538165c071915ecdf7b15c9f8f4152eeb8e1526407d151fd8b1143b447a13d5d6711398ef50
  | 8, 2 => 0x3c5548163bef7fd43b6203c23ac240543ab903833a909cad3a5d6d8d3a4ff2593a3de66b39def1f938b5980338066d96378e462f37839df3375cae673758d8c13681c02036703f8936650291360b2631357b370535758c3a353ad8eb351f28e73517af4534f24128340a2dc333fa8a6f327bf053321af598316d48f431579351313616a92f0cf3a02efb36e42ee480802e5e87332e5ad0f42e1d54c32de250752dc2dfc42d85324f2d3e919c2ccb26342b7606152b6edaf12b61d0852b44983c2adb030f2a7f57d22a709c152a4383fa2a03bd0c29c14690299e18fb298a64c92946da27292cd5a028f77bf628c93b4a28c7ba932835eea327b71d742788a41f
  | 8, 3 => 0x4fd5168d4fb656414f47666b4f3dc68f4f23b3f54eca5aec4e456e254ddd2f934d654bd94d625a1e4d1f0d0a4c976bcf4c5c6bea4c3413564c197ce34beff0934b8bd0864a46c8134982a83a48729a87485d335648262bfc47fa03ff47e83f4847aa86504732c7a14719203d460f732745c4a49d455186bb451cc42c451c491b451304ac44bce07c443d19be4424224d43cc671743007ac442f46acb4273a13c41ee016441bedf3841a5e61041579f7d4127055140fbaa51404f1c0b404bf1993ff68f7c3fb6052e3f3c68383ef803273ebff62d3e95daab3e8e344a3e5686343e110dca3dd234a33d5b38783d4653de3d421e443cecc7523ceb48163c82caf5
  | 8, 4 => 0x62f571bb62e4a82461ba2ea6619d587e611f4c956119ebcc60e283725ffebdc45f41db0e5f0070025efb95e65ec4e5225e39d9dc5dfdfb1f5df314645d9313835d2251fb5d16d8ca5ce185ba5c99a7b05bf1e6dd5bc117205b8e454f5b642e405b4549cd5b03cc9f5abc8ed05ab837c45ab1743c5a9e160e5a04d7e259ae26245985c237596d879458d9d4175843cc1457b36da457273c375709eed657071c3856fefd6556f6dacc56d70d6f56cab36256bc14ea563eb4525628883b55b0691a54c439e754b439e8549491a2547a381d53f686ff53af9a6d536d36bc52d9dbb352bb119b5288adbf51e8ca485169f3c25148bef55146eedb50bb997150a4bc87
  | 8, 5 => 0x77e702e177b1a93777666fac775fe21d7703944876f5200b769239d87656ba3b7610422375a338447583527675799391744b2fc67433b9e77432ac4a74202eff7404923073f2d57473c806ee737eae2a731551ac723112c2722f1a60712eded371246430709f29e06ff842d26fe334a96fbcfbd86efb5b9c6ecdba586def1a866dc9ac696ce1db266c7230226c3fb0cc6c2af9786c21c35c6be59fe46bd100ab6ba28d8669f7689d698745fb696c7d4d68fd01ac68cac957689a8b93687be4eb686b79bd67c38335679d2e7c670c27f9668492776673a3f3661c891c65a9e55465a07173658d4dec657e3cb1650d0185649c97a1640b0b2163e0daa3632cf898
  | 8, 6 => 0x8a80765f8a4c21108a31c07589e55ab8896c6154891d8b73890870db88f3d1a288d9bf08888cc9de887d9a7e87d44ae687b9792f878f7c00878bfb77874219ae873abcfc866a8faf863dcb3485a5fba685618e77852a6cca85096e75847d64f584515c62843c7a358335bccb8245fc6c8160916380f8674380bf2f298059a252800163fe7fd0a08c7f4caa8d7f3218677eb1fcf27e6dab6a7e66cd0b7e22d36f7ddf8e827da9a8a77d8efbe07d7af2fe7d6c23487cd1c3137c35fc257c29ac4f7b71e4607b4906297b34b1e67b0410d47a915ed17a7d51517a73dcc57a72d59579eed83c79eac4a4796de2c778e8b0d5789c2ad678684b4e781bbe88781b5a2d
  | 8, 7 => 0xa493f4f9a3bc95ada34944c9a2bcd0bba2856c09a1f93924a1d9244aa1798e489ff6a0259fe86e8d9f7083209f665d639eb0b8559e7fde839e6b37349e57715f9d99e6009d7dd3be9c2db8489be8037b9b2729919af4a6149a6fb1559a24df759a1f044199e605dd99b0d3c299563c299953801d98a02c33980b9786973ed5bb973e1753972cc7c8971576b396f806e595f6170295a5e4029575775e93ed392e92e0a5cc92b76c1d920cf37f916cbbed90ca03d590bff9e990bdf7529073265d904481bd8fac9e2b8f50254b8f36318c8dbb17a38d8d8c8c8d7050208d6ad0bf8d6196138cf5db518c711cae8c564a1f8c2c63ac8bd5dd3d8af104c38abc432d
  | 8, 8 => 0xbbe65413bb73ec4ebb314856bac7e909ba6412eaba5dd02cba193071ba0fad65ba0d321fb94a71c2b917cd8fb91526ddb7304f88b6e1f9a3b6b87180b5f3d32ab428e0a8b4125d4eb359fd8cb2fefee4b1b9b89cb12b8a76b0ba412eb0a24d24afe6373aafb0dd90af18598aaec60e88ae42d19aadeac070adba9d43ada8e087ad59fbe6acfa78fdac905a35ac36fad4ac0707d9ac03c689abd1ae2fab8343f3ab31a285aae6729eaa8f5ebaaa0ea173a9dcb0daa9873909a9167427a8cdcb30a8b166afa87d0737a873edcca854886da8249728a7b45779a7a52599a787170ba7325707a637c91aa5e1048ba5bb94fba5863b51a570bcdca4df6420a4df4548
  | 8, 9 => 0xd0198869cf2bfc21cf2a06eacf0f4546ce8acdcdce88a557cd8669b3cd75390ecd087d4bccf611f9ccb1442eccaea0ebcb82b72ccb4cccc0cb0bf4d2caada87dca247a61c9a9074bc93813c2c88e04d1c8281008c7b2b977c78ef939c77f12c8c749d4ecc6961c3bc665ab70c5af4d4cc5abd254c57678aac51ebd74c50159e2c4fea445c4724e40c401c7bcc3c94e1ec3951c46c35c2706c31a71ffc30c1d85c25b793ec24ca125c24a4dcbc2054b3fc1c961a3c1a17268c1905420c18d666cc13ca045c0b1d38bc068b8e9bf932072bf604b5fbeb27013beaa9bedbe46a967be3cff8dbde04f65bda79e73bd29a123bcfc50b1bca947c7bc493651bbec2fc5
  | 8, 10 => 0xe98d012ee955a311e90c618ae8a0331ee89b55bce7b46f4be7a23e5ee7919837e75a5974e6dd75bfe646e807e5e6e061e5ca1755e5b9d19ce548998ee4f1973be4c3df4fe48cb912e48b24f7e3e7eb29e39c45fae37423f2e2b31bb3e2699555e1daa23be1b418c1e10884fde05891e7e052c65fe02ff8c6dfdc66f4df3590d5dde4342cdd4e61d9dcdb46dbdcae7700dbed03a1db8f2f5ddb22e5a3da3e4308da3bba91d9ce1a0cd9ab3204d8a178c2d8a058a1d886ad6cd85153c2d702bf77d6069045d5a17579d56e1b5dd4a43cbbd4950c5cd422d79ed4029aa7d3261dd9d2ffd68cd2ef3c3dd2e7ae7fd2cc32a8d289d360d170931fd0a58c92d0a04b2c
  | 8, 11 => 0xfe2600bafe02d276fdcbb131fdae81a5fd7c02acfcd07d12fc5f5fe7fc481500fb8c9ad2fb7f6cb6fb741cc7faea3f8cfa8ae9a3fa551912fa15893bf9305a69f9073b8ff7e6f7f4f7e43a7df7cc7253f6ba45b7f6b1a46cf65f52daf65a6128f5fca222f5cfbdb3f5b7f4c5f589f083f50052a3f4ea3e47f4d53b27f4a87c20f383df66f3481209f2d2750bf2cdd8a2f29d48ebf16dda4df110d2ecf0fa02bdf0ec9208f0cb414af0ca0198f0c94cbff02010b5efa70086efa22a00ef7f5168ef56e089ee43f5cfee2ab061ed4cb68ced407379ed235708ec87022dec49cb77ec06ed34ec02065ceb5d2db6ea7dd9e1ea205b2ae9ece1f0e9dfcb52e9b0e5b2
  | 8, 12 => 0xff86af3aff4ee851ff42f187fe9888c1fe2ccde8
  | 9, 0 => 0xfbb07c3ff98822dedac79d07d292fa8ecd087d4bcbc2a3a1be137c31b2f317faac905a35aa179779a31aba40a11191f49222e7707b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d475dbbe83f2081f13dd5d1c1343d60ba2eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x84308809808000000000800000000040000000002000000000141100420c0c00000000040000000000002a26010061108404c0610c220260200310c0200
  | 6, 0 => 0x20000000001800000000040000000002000000000200000000000000000000400000c4100ce8a88418180000000002308402a6060000000000002088010180000000008000000000400000000008e312629818000000000800000000080000000005000000000105594314c0c006218040000000000020022a821018000031040000000000000045108203000000000127594314c0c008420240200000c0100
  | 6, 1 => 0x308809008000031040000000000040000000002000000000000000000000000000000000000000020000000001000003104002aca18a606000000000400000000010000000000800802104060000000002000000708015195400c0e38c498a606000000000200000000020000031040000629aa4060000000004000000000000000000008000000000400000000000000000001000000444000000000008000000a100
  | 6, 2 => 0x8c2100a981800000000100000000004000000000200000000020000000000000c2202402000000000000000000010000000000a308402a606000001210000000600800000000001000000000040000000004e220284180800000000000000000008546550030300000000010000000000800000000040000006100000000108000000000008000000000400000000020030880900e7454420c0c000000000415650c5303
  | 6, 3 => 0x1000000000100000000004000000a100000000000100000000000000000420000000000020ab286298195195400c0c00842024020036454203000000000100000000008000000000400000000000020884101800000000080000000008006110120100000000010000000001000c220240200000c4100000000000075189314c0e108c18a6079d151083032a32a801818000030040000000000000000000002
  | 6, 4 => 0x400000070800000000000a008c10a606000000000400000000010015130080000000242000000000004000000888000184404806308402a606000000000000000000010000003841400a898040000421012010030880900c70c5420c0c00000000000000011100
  | 7, 0 => 0x7081800000000100000188200000000000700000600800018c45480c008001c40600000000000000000000000000184000000000006000000000200000030800008542080c0000000004000000610100000000010000000000800002002060002905203000006088080000000004006282a4060000012100002128410180000000020000000000e0003815203000000108000000008400000301c4060015108203
  | 7, 1 => 0x2320a90180000000008008021040600068c5203000002a08080000000008000000000a006210120300000000000000242080c000301c406000000000200000000040000030440400090a8406000000000200302641018000000000000801aa406000000e1010001c0a901800d435480c000000000e00000c0100000000000100000000008000c9a84060000000001003088a9018000000000800000042000031508203
  | 7, 2 => 0x28001600880c00050a840600214c520300000840808000000000800c422a40600000c110100000000018000000001000000000100045514203000000b0818000e05880c00000000100000000007000000708080000058404000301c40600164d4203000042a10180000000020000902c406000000000200000050800000042040400c2a104060000000000000240b1018000000002000070a840600058c5203
  | 7, 3 => 0x50800001201880c008402a40600000000010002a0910180000000010000000000400000c410000000090800000000001c0000000004000000e10000000000000019401880c000b0144060000000002000000000000000314404000b20a40600000000050000000000000000000200060188400006011520300000000010018542080c0062a2a4060004806203001326a10180000000000000502a4060061101201
  | 7, 4 => 0xa8841018010031480c0000000006000480e20300000000040000000000000000000000000000005000148a9018000000001c004281c40600000000030000c84101800000484000000000000000481520300000088800000000001c0000000000000000000000000000000018841480c000000000400048c520300000000020018532080c000000c20200350d5203000048a901800000000000000000004000480e203
  | 7, 5 => 0x800000000080000000000006141620300000000010000000001c000000000600000000000002c841018000e42080c000c82440600039002030000062080000000000140000000004002641220300000608808001205480c0000000008000480e20300024801018008505480c000000c20200315082030000000001000000284040000000010000000e101003108a9018000000000800092004060000000002
  | 7, 6 => 0x1c000712a40600068152030000060080000000000080000180200000000000700000000028001904880c00000a8202001040e20300014801018018542080c008020a406000010810100000608808001904880c00840aa4060000000001000000000380000000000000000000400420152030021886901800000000000000000010000000000200000070808000625480c00000000060000012101
  | 7, 7 => 0xc6a9018005805480c002c01c4060000000000000000000100000000004008c98a4060000054101000042a1018000000001c000000000400000c010000000000010005445480c000000000200000000020012a0a9018019540080c0000024202000000000000024031018000000000c00c2a104060000104103000000000080000310400002082a406000001210300000000000018440480400000000060000000002
  | 7, 8 => 0x2002a1018000001840000ca18a40600000000020010a0510180000310400004c824406000681520300000000010000e35480c000018820000068c520300000088800000e05480c000018a20600008c52030000000001800000000000000000000000000000000000000038010042080c000000000400000161010010a011018000a15080c00000000100000000002000000000180151300800004c8244060005915203
  | 7, 9 => 0x14011018001945080c00c282c4060016015203000000000080000420404000000000000000000020032a841018000000000000000000060061101201000000000100000000000000b20040600000c410000000090808001a42080c000000000e00000000020000084081800c542080c002c9a840600455142030010a091018001535480c00000000100000000002000000000100000000008000518a406006150c203
  | 7, 10 => 0x10011545080c000912a406000000e101000326a1018000000000000c2a104060000000000000008a08180000000008000000000400104122030000000000000004044040000000010006010520300000840808011805480c008022a40600314152030000000003800000000000000000010000000000800230429018000242080c00000000100006412203000000000100000000008008c0044060004908203
  | 7, 11 => 0x18a0b1018000e31480c006c8a84060000000008000000000400000048400000502a40600000061000001c031018008505880c000018a2020062101203000000000280000000004000000c2020016412203000008088080000000018000000000400264d420300000000000000000000800c0990406000690820300000000000001201880c0000004200000000610000000000040000000001c000b0a84060000000004
  | 7, 12 => 0x142a1018000203880c000018220200048152030000000004000c515480c000000000e000280620300000000020001205480c000001c20600460152030018a0a9018000231480c0000000000000000e101000000000400000000010000000001000350d5203000042a10180000038400000901c40600000c4100000000000400000000010000000000e000480e20300004031018018843480c00000000100000000007
  | 7, 13 => 0x140a9018010015080c008282a40600000000000002c841018001904880c00000142000000016101000042a90180000028400000000000a000000000200328031018000a05880c000501c40600000000070001c829018000000000c0000000010000000000300000000040000000001c000002c202000000000000000000008011935080c000702a40600028c520300000000038001235480c00000000000000816203
  | 7, 14 => 0x8880000000484000000188200000000000000000000010000000000400000000100000000003000000000380000000000000000000000400c520300000000038000000001c000321040600150152030000005080000000000080042a0040600364542030000084080800001504040000000006000000000000230629018000000002000c420a406000285520300000000018000004440000000000040000000000
  | 7, 15 => 0x31440400c420a40600029002030018a0b10180101420804000000000e002641220300000000010001615080c002a01c4060000002100001320910180000008400008402a406004310d20300000000008000000000800ca18a406003150820300000000008000000002000caa004060003908203000000000100000000020004c8244060005508203001320a9018001605480c00649904060000000003
  | 7, 16 => 0x30a0b101800000000080000000004000081220300032091018000a31480c000000c20200000c510100000840808009425480c0007024406001601520300000090808000000001c000322a406000000210000000000010000000001c000000000a00008c52030002c07101800000184000007210406001501520300000050800000004840c008021040600048c520300000000040001925080c00ca01c4060000000000
  | 7, 17 => 0xa00880c000001c2000016412203000328a10180000404404000000000e000000e100000000708080000000008000002c206000281220300308809008018532080c000920a40600000000020023005101800003104000000014202004540e2030000008880000003004000000000010000000000400000000030000005840400000000040000000007003126290180000000008000000c2000000000002
  | 7, 18 => 0xb26a1018000000000000000000060000000003000b00a9018018425480c000001c20000400c520300212841018018543080c00800a8406000000000100000000010019431480c00000000020000000002000000000380000028404008000c406000681520300000000010000000000800c498a4060000000002000000000280000420404000000000e000000000100000000010011505480c00000000040046002203
  | 7, 19 => 0x18000000000000000000040000000000000000000180000000020000921040600604c8203000006208000000000000000002420000160152030000009080000000000000000000010000000000200000000010000030440400c22024020000000008002000b10180000404404000000000e006311520300200071018000000000c000001c20600064d4203000000000100000000008000d2104060000000007
  | 7, 20 => 0x10018542080c000002c202000000e1000000084080800000000000000000010000000000800000000000011831480c000020820600068c520300000000040018435480c0000000000000001210000024841018000000000000090a840600000000080010a84101800c505880c00000000100000054101000006a0818000000000800000000040062101203002002a9018000031040000000000100000000002
  | 7, 21 => 0x828410180000000008000100c406006210d203000000000380000000000000718a4060036454203000002a08080000028400000502c4060000000003001284a9018001531480c000000000400001011010010a071018005405480c00002102020000000006000000000000000000004000000000e0000000008000040b1018000000002000000a8202001500e2030002c091018000005840c00000000040000000002
  | 7, 22 => 0x3280910180000000020000000000e000080e20300000000010000000000c000000000a00614c820300000050808000000001c0000000006000000000200000000000000a01880c00002022020062105203002300a9018018005880c006282a406000000210000000600800000004840400000000040042095203000006008000000044400000000000800000000000010a0a9018001245480c000000000e0000000000
  | 7, 23 => 0x40000203880c000021a2060000000005000140a9018000000000c000000000e00624c520300000000038000000001c00000000040004900203000006288080000310400002c01c406000390820300014629018018845480c004c8244060000000005000140710180000000000000021020600000c010000000000038000a05480c000718a406000000000200004629018010031480c008c9a84060000006100
  | 7, 24 => 0x10019540080c0064990406000381520300032091018000000000400c282c40600314162030000084080800000484040000014200006150820300000000040000002840000ca98a406000000000200000000000000000001c000501c406000000000200014801018000000000000000000000000000001002106a901800000000040000000010000000000100000000010010805480c000302a406004310d203
  | 7, 25 => 0x380000300400000718a406002141220300032091018000000001000000000040000000002000000000000000300400002a01c406006150820300000000010000204880c000000000a00054542030002c031018000603880c000000000e000485420300000000010005904880c0000000002000000000200000088800000000000000000000040000000002000000000100000028404000000000a0016415203
  | 7, 26 => 0x1c0a90180000000008004298a4060000000002000340a901800c505880c000000000400000000080030a8610180000000000000000000600314152030002c071018000000000c002a02a406000000000200000050808000a04880c000918a406000000000300000000020001605480c000c928406000001210100000000010000003840000000000020000000000001b20a9018000605480c004c8244060000012100
  | 7, 27 => 0x18a841018001603880c00000000000000000008000002a0808001904880c008c014406004001620300000000038000000000c000000001000000000020003484101800000000000000000000006141620300000628808000204880c000000001000000021000001c2a9018000000000c002a01c406002150520300000000000000000000800c2a18406000001210300024629018000000001c00000000040005815203
  | 7, 28 => 0x1000d904880c000502440600000121010010a051018010001880c00000000040003908203000000000100000404404000002c20200000000020000084080800003144040000024200000490820300000000020000000002000000000100000812203000000000000000000010000000000e00000000080000000000800000184000042804406000490820300000808808000000001c00050244060000006100
  | 7, 29 => 0x8000000000a00000000080000062080000000000000000014202000000000300000050800000000001c000002c202000000a1000002c031018010031480c00001882000004815203000000000100000310400000000000c006311520300000070800010003880c000020220200000111000020a84101800c525480c000b0a840600000c010000000000010010942080c000121040600104c5203
  | 7, 30 => 0x18019431480c000d18a40600214952030002462901800000000080000000004004000e20300000000000000002840000000000100002895203000242a1018018843480c000000000400000000020001c629018004102880c000900c406000001110000000000000009425480c004c9a8406000000000200000000028000004440000000000000000108103000000000000000018404000112a4060000000000
  | 7, 31 => 0x38000000000c000902a4060000000008002326a101800001504040000000000000000000800000010800000203880c00090a840600000000020000000002800003044040000000006000000000800000620800001205880c00000222000000012100000240710180000000000000000000400000000070018a6a90180000018404008c02a406006150820300000000000018005880c006282a406000000a100
  | 7, 32 => 0x10018131480c000b21040600028d520300032091018000000000c006c8a8406000001210100000000038010005880c000502a406000005410100000070800000000000800000000100000000008000000b08080000000020000000000000000c1101000006208000000058404002a21040600008d520300000030800000a03880c000902c4060000000001000242a9018000000001c000001c2020021416203
  | 7, 33 => 0xb0071018001625480c004c8244060000000000003108a90180000000010008aa1040600650c5203001926410180000000018002082c4060000000008000000b0808005425480c0000000006000000000700000000010000000000800000000040000000002000000b08080000000010000000000400614c820300000000000000000001c0000000004000008010400000000020000000001c00000000080000000008
  | 7, 34 => 0x40000000000c0000000006000649420300024629018001240080c00001882000000000006000000000100000000000000000001000000000070010a801018019504880c000000000e0000000002000000000200000420404004c824406000000e10000000000038019540080c000001c20000611012010000000001800000584040000000002000010810100024801018000030040000000000040000000002
  | 7, 35 => 0x100000000000000000000400000000080002a031018001200880c00c002c406000581520300000000040000231480c000000001000000121010000000001000000000040000000010004010820300034429018000000000c000000000400150d5203000320910180000000008000001c200000001210000308809008001603880c000018a202001600e20300132091018018542080c000000000000048c5203
  | 7, 36 => 0x1c051018000000000c0000000004000000a101002004a9018001503880c000000000600028122030000c0a901800000000000000024202000000a1000023005101800000000000000000006000000000200000000040001202880c000000000000000000070001c011018000a31480c000000000400000000010018a8290180000000008000000001000064122030000c071018018c45480c000102440600058d5203
  | 7, 37 => 0x5840c008c0044060002802203000328a1018000e31480c000120a406001600e20300000088800000000000400000000100000000002
  | 8, 0 => 0xa881800004044040000000002000005410300000000008000031440c000000000000000c510300000000018000005840c00000aa206000000e10300000050818000015040c0000000000000000000300000000008000001840c0000000010000000000100000000000000032040c00001aa2060000101103000000000080000000004000001c206000001210100000000018000001840c00002182060000006100
  | 8, 1 => 0xb0808000001840c000012a20600001141030000080081800000000040000014206000000000200000000008000000001c0000202206000005410100000000008000000000c000001c206000010010300000000000000005440c000002a20600000161030000000004000000000040000024202000005410300000640818000004840c0000000002000000000800000070818000005840c000001c2060000085103
  | 8, 2 => 0xb0818000005440c000020220200000c5103000006a0818000000840c0000022200000000000000000608818000000000c00000000000000000008000000000380000000020000002a206000000e10300000000000000015040c00000142000000000002000000000080000420404000018a2020000000000000000908000000000008000018a206000000000100000840808000003840000000000100000115103
  | 8, 3 => 0xb0818000005440c0000000000000000a10300000000000000004840c000000000600000c110100000628818000001840c000000000e000005410300000000008000032440c00000000000000002103000000000100000000000000022a206000000000200000050808000021440c0000000000000001210300000050818000040040c000000000e000000000000000808808000000000000000000040000100103
  | 8, 4 => 0x2a0818000042040c00002122060000105103000000508180000000000000000000e0000000002000000000080000000004000002a206000010810100000648818000000001c00000000040000000000000006a8818000000840c00000242060000015103000004a0818000003840c0000000010000000000300000000000000004840c0000024206000000000800000600800000000002000000000020000000001
  | 8, 5 => 0x808818000005840c0000102206000008110300000000010000003840c0000000000000000000700000090818000043040c0000000004000005410300000000008000004840c00000000060000000002000008408180000038400000002c202000001210000000050818000000000c00000000060000016103000000908180000000000000002c20600000d5103000002a0808000003840c00002102060000000007
  | 8, 6 => 0xc00000000040000016103000000a88180000000000000018a202000010810300000000010000000002000000000020000000008000000000080000000000000001c2060000000001000000000000000000008000000001000000000030000000000800000000000000000004000000000800000620800000015040400000000000000000001000000508180000000004000020a2060000000000
  | 8, 7 => 0x840808000032040c0000014202000000e10300000428818000040040c000018a202000000000300000000038000000001c0000014202000000a10000000000000000025440c00000822060000055103000000308180000310400000000c206000001210300000000010000000000800002002060000000007000006a88180000000004000000c2020000055103000006288180000000000000018a2020000000002
  | 8, 8 => 0x8000042040c000000000e000000e1010000007081800000000000000228206000000210300000800818000000000000002022020000000008000000000100000000000000000000e00000d4103000000a8818000030440c000000000e000000a10300000000040000003840c00000000100000000007000000a881800000184040000000010000000000000000000000000003840c000018a2060000000001
  | 8, 9 => 0x6208000000058404000020220200000000020000007081800000000000000000006000000000200000628818000004840c00000a8202000010d10300000088800000000001c00000000080000000003000000000080000000000000018a206000010c103000000000400000000004000018820000000061030000000000800000000200000014200000010810100000000038000030440400000000020000000000
  | 8, 10 => 0x1c0000000010000000e103000000a8818000042040c0000000000000000e1030000000004000000000000000000000000000a103000000000380000000020000020a206000000000300000000000000032440c0000000000000000a10300000030818000000000c000000000e000000000700000000000000000840c000000000e0000016101000000a8818000000000400000000060000002103
  | 8, 11 => 0x840818000042040c000000000000000000070000082881800000484040000000002000000000200000030800000025440c0000000006000000610100000000008000001840c0000000000000010d10300000840818000042440c000000000000000000080000009081800000084000000000006000000000800000000040000000000400000242060000000000000000a8818000025040c00000242060000012103
  | 8, 12 => 0x18000004840c000000000400000161030000000000800000000040000004200000004110300000000018000031440400001822020000000001000000a8818000005840c0000000002000010810300000000040000015040c000001c20200000061030000000001000000000040000000000000000a10300000070818000042440c000001c2000000054103000000b0808000000002000000000040000000000
  | 8, 13 => 0x4000000000200000000004000000000100000640818000031440c0000000000000000e103000004288180000314404000002c206000000a10100000840818000045440c000000000200000c510300000000010000040040c000021020600000551030000000003800003104000000000000000000000300000000018000005440c00000000040000006100000006a88180000038404000001c2060000081103
  | 8, 14 => 0x10000042040c00000042000000000001000000000380000000004000001420600000000010000000000800000284040000200206000000a10300000000000000045040c00000042060000000002000000b0818000040040c0000000010000000000800000000008000000840c00000000080000000001000000000180000000020000002a2060000000003000000000000000048400000002420600000c5103
  | 8, 15 => 0x2a0808000000002000000a82060000115103000000000100000018404000018a20600000c910300000428818000010440c0000024206000000000000000600800000000000800000000000000000000000000b0808000003840000000000020000054103000000000100000018400000000000e000000000000000000000000004840400000a8202000000000200000000010000004840c00000242000000000002
  | 8, 16 => 0x80000000008000000c20600000c110100000010818000002840c00000042060000000007000000000080000300400000000001000000c110100000070808000000000c00000000100000000001000004a081800000584040000000000000001610300000010818000003840400000242060000000000000000b0818000000000c000002a20600000c510300000628818000000002000000000000000000008
  | 8, 17 => 0x30818000000001c0000218206000000000700000000000000000840c00000aa2060000081103000008008180000008400000021a206000000000700000000000000005440c0000000000000000610300000050818000031440c000000000e00000000000000000001000000000000000024200000000000000000050818000002840c0000000006000000000300000000008000000000800002102060000109103
  | 8, 18 => 0x8000031440c000001c206000000000000000600800000030440c0000082206000000000800000000040000000002000000000040000000002000000b0818000003840c000000001000000541030000000003800000000200000000004000000000100000000008000042040c0000000006000000610300000050818000015040c0000202206000000610000000000010000042040c00000000000000000007
  | 8, 19 => 0x2a0818000002840c0000000000000000000100000840818000000001c000012a206000001610300000010818000000000c0000202202000000000000000000010000000840c00002282060000016103000000000400000000008000000000400000121010000062080000000000040000000000000001510300000000040000000000c00000242020000108101000000b0818000005840c000002a20600000c5103
  | 8, 20 => 0x40000000000400000142000000006101000000a8818000031440c0000014202000000610300000000010000000000c0000210206000000000300000030800000040040c000020020600000d410300000608818000000000400000242020000100103000000000200000044400000002c20600000941030000000000000000484000000000010000000000100000628818000000002000000142000000000000
  | 8, 21 => 0x38000021440c0000014206000010810100000428818000045440c0000000004000000610100000840818000040040c000000c206000000000100000600800000002840c0000000004000001610300000608808000015040c000000000000000000020000000003800000000080000024206000000e10100000010818000000001c00000a8206000001110000000090818000000001c000000000e0000000000
  | 8, 22 => 0x62880800000000040000004206000010d10300000000008000025440c000000000600000c510300000000008000000000000000000020000002103000000908180000304404000020220200000151030000007080000000000080000210206000000e10100000000008000003840c000018a206000001210300000088800000003840c000000000000000c510300000000038000041440c00000000000000000008
  | 8, 23 => 0x8000035040c0000000002000000a10100000840818000010440c000018a206000000210000000070800000005840c000000000e000000000800000000008000000001c0000000002000000000700000088800000004840c0000000000000010010300000000038000002840c000021020600000000070000000000000000000040000000004000000a10000000000008000003840c0000000006000000a103
  | 8, 24 => 0x1510300000000008000000001c00000000000000000000
  | 9, 0 => 0x800000000040000000006000000000300000000008000000000c000000000600000000030000000000000000000040000000006000000000300000000018000000000c0000000006000000000000000000018000000000c000000000600000000030000000000000000000040000000006000000000100000000000000000000000000000060000000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 2 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 3 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 4 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 5 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 6 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 7 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 8 => checkCutEntry dom_111 roots_111 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 34 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 34 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_272 : ∀ i, 272 ≤ i → i < 279 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 272 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 279 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272)))))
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
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1082 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 1072 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1082 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))) (range_split (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)) (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528)))))) (range_split (range_split (range_split (range_split (range_split z7_544 z7_560) (range_split z7_576 z7_592)) (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656))) (range_split (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720)) (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800))))) (range_split (range_split (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864)) (range_split (range_split z7_880 z7_896) (range_split z7_912 z7_928))) (range_split (range_split (range_split z7_944 z7_960) (range_split z7_976 z7_992)) (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 (range_split z7_1056 z7_1072)))))))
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
private theorem z8 : ∀ i, 0 ≤ i → i < 544 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256))))) (range_split (range_split (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384))) (range_split (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448)) (range_split (range_split z8_464 z8_480) (range_split z8_496 (range_split z8_512 z8_528))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 38 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 38 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282365732515575372138571511489363968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_109743__k11_aux

theorem PEqualNP.Outside.V_meta_109743__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732515575372138571511489363968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732515575372138571511489363968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109743__k11_aux.upper, PEqualNP.Outside.V_meta_109743__k11_aux.lower⟩
