import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130399__k11_aux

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

def dom_50 : Nat := 0x5000500050005
def goal_50 : Nat := 0x3333cccc000000003333cccc000000003333cccc000000003333cccc00000000
def roots_50 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xa880a880a880a880a880a880a880a880a880a880a880a880a880a880a880a88
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xbbbbccccaaaa8888bbbbccccaaaa8888bbbbccccaaaa8888bbbbccccaaaa8888
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xf3f3cccc00000000f3f3cccc00000000f3f3cccc00000000f3f3cccc00000000
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0x3333ffcc000000003333ffcc000000003333ffcc000000003333ffcc00000000
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xaaa0a000aaa0a000aaa0a000aaa0a000aaa0a000aaa0a000aaa0a000aaa0a00
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xfcc0fcc000000000fcc0fcc000000000fcc0fcc000000000fcc0fcc00000000
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfff0f00000000000fff0f00000000000fff0f00000000000fff0f0000000000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xaaa0a880aaa0a880aaa0a880aaa0a880aaa0a880aaa0a880aaa0a880aaa0a88
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xfcc0fcc0a880a880fcc0fcc0a880a880fcc0fcc0a880a880fcc0fcc0a880a88
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xfbfbccccaaaa8888fbfbccccaaaa8888fbfbccccaaaa8888fbfbccccaaaa8888
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xbbbbffccaaaaaa88bbbbffccaaaaaa88bbbbffccaaaaaa88bbbbffccaaaaaa88
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x3f30fcc0000000003f30fcc0000000003f30fcc0000000003f30fcc00000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfff0f000aaa0a000fff0f000aaa0a000fff0f000aaa0a000fff0f000aaa0a00
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xbfb0fcc0aaa0a880bfb0fcc0aaa0a880bfb0fcc0aaa0a880bfb0fcc0aaa0a88
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_50
def pairsG : List (Nat × Nat) := [(2, 34), (16, 48), (32, 34), (32, 48), (50, 34), (50, 48)]
def r1sG : List Nat := [2, 16, 32, 32, 50, 50]
def r2sG : List Nat := [34, 48, 34, 48, 34, 48]
def mpG : Nat := 0x3f
def pool6G : List Nat := [55191170851362]
def xsM : List Nat := roots_50.map (· &&& dom_50)
def goalM : Nat := goal_50 &&& dom_50
def NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x670910d1
  | 3, 0 => 0xc0eca5b59d91fdab639ee085153dac9c
  | 4, 0 => 0x639ee085
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x140014800080008000c000400040004a000a0000000140000001400028000000000004000400000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x82
  | 3, 0, 0 => 0x531b54da86d03
  | 4, 0, 0 => 0xd43
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 51 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x33b1f32c30
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa95feaa95
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_50 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_50 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_50 == dom_50) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_50 goalM u ys) : RunD dom_50 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_50 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
  scr dom_50 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_50 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_50 roots_50 goal_50 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_50 goal_50 := by
    have h0 : isConstB dom_50 goal_50 = false := by decide +kernel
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

end S_50

theorem low_50 : Lower dom_50 roots_50 goal_50 5 := S_50.noCircuit

namespace S_15
def pairsG : List (Nat × Nat) := [(1, 3), (1, 9), (2, 3), (5, 7), (6, 7), (15, 7), (8, 9), (13, 9), (10, 11), (15, 11)]
def r1sG : List Nat := [1, 1, 2, 5, 6, 15, 8, 13, 10, 15]
def r2sG : List Nat := [3, 9, 3, 7, 7, 7, 9, 9, 11, 11]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [16557350781699]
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
  | 0, 0 => 0xf82b8cd2ab
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0838cf7ff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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

theorem low_51 : Lower dom_51 roots_51 goal_51 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a, 2, 3)] (by decide +kernel) (by decide +kernel) low_50

theorem low_54 : Lower dom_54 roots_54 goal_54 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50005000500050, 50, 54)] (by decide +kernel) (by decide +kernel) low_50

theorem low_58 : Lower dom_58 roots_58 goal_58 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x500050005000500, 32, 40)] (by decide +kernel) (by decide +kernel) low_50

def isoMv_29 : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]
theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_iso isoMv_29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def isoMv_46 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]
theorem low_46 : Lower dom_46 roots_46 goal_46 5 :=
  lower_iso isoMv_46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def isoMv_60 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]
theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

theorem low_31 : Lower dom_31 roots_31 goal_31 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc, 1, 3)] (by decide +kernel) (by decide +kernel) low_29

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 2, 3)] (by decide +kernel) (by decide +kernel) low_46

theorem low_55 : Lower dom_55 roots_55 goal_55 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 2, 3)] (by decide +kernel) (by decide +kernel) low_54

theorem low_59 : Lower dom_59 roots_59 goal_59 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 2, 3)] (by decide +kernel) (by decide +kernel) low_58

namespace S_62
def pairsG : List (Nat × Nat) := [(2, 34), (6, 38), (8, 40), (10, 42), (16, 48), (20, 52), (22, 54), (24, 56), (32, 34), (32, 40), (32, 48), (50, 34), (36, 38), (36, 52), (46, 38), (44, 40), (46, 42), (58, 42), (50, 48), (50, 54), (60, 52), (62, 54), (58, 56), (60, 56)]
def r1sG : List Nat := [2, 6, 8, 10, 16, 20, 22, 24, 32, 32, 32, 50, 36, 36, 46, 44, 46, 58, 50, 50, 60, 62, 58, 60]
def r2sG : List Nat := [34, 38, 40, 42, 48, 52, 54, 56, 34, 40, 48, 34, 38, 52, 38, 40, 42, 42, 48, 54, 52, 54, 56, 56]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [68437051318818]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 18
  | 5 => 168
  | 6 => 138
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf91bd165ec64be83eb9802eac18a02ac97f45ee96ecb887e6a12656469eca0e969ea6e23621149f461e2da9a484f25e9439f6c9c3cb6d9ae3b98130739c973d0132fefc80fc43a42
  | 5, 0 => 0x40e74bdf40e4d7d03f70beee3f6e8c283f6de0e93eb9a5c63cd1cc4f3bd8e5cb3b8c9aa939b957ce3864d2373638131834cc3c7134a677f633f4e570324edf1b32187f6c31c95a622e345f442c23c3b82b3f0d572b178ed22a1beedf2851e8f4276d3ad12755477b255adc7524d84d81228a024e212ffa8e2120f48c1fdcef291f797f041e9ff53d1e00fb631dd343ee1a3a08f21985909018a0e26d17b655ee176294b516102f2d15aac36c142c87fd13d7e10b1210bf4411951cb1111c310c0ef75dc40e703b730e2272750d8767bb0d4243070d397a5d0c88a11c0aa9338a09f26c9d07d2dea00651ea1404834add03c03f7a037d894602e4069401b92891
  | 5, 1 => 0x937b58599379259391849fe68fbe66258f7c5f258a791d1189b5e12f88fb9ec38733be1f87117d9982a74165829f65e57b57183c7b14c0ea7a940d237a27641176d1424576be56b976bc23f375a8616c72cb50fe72aa8ea871dddd5971d0ebde717a8e5a708851866e5dae086e31569b6b3104a868b992cf65bfd4386526ca77631112cc630509b462ae35f662026a24620039d96125490b611079bd5df997295c1c76c65aea7fe15a38622259568a545953b3ff59199d535456f3c75364a29c5007a29d4fd1da444efb8ecc4e968eae4d9beab24cfad8264baf2d7849a6e911489c8e6a484f25e94848cd3147d9835145c12d5f444fa683444b92d341b1e796
  | 5, 2 => 0xf9915147f3746347eaa59e17e7d07f26e4a80ae3e09bde8be02bd928dd06382eda2bf89fda29c5d9d2377178d14b7666cf61b1a7ce5bb87ccac6bd5eca68b2c1c3abbc83bcc42c3aba65a208b9f7baeeb88e7d9fb759fc01b5ea05f8b5e7d332b448b408a76f3c07a71dad94a71b7acea3610788a1cbd823a050f84a9cf4933c9cf260769c53669c9b905b83997696ea98823993987a5e0a970e20b195bd7503
  | 6, 0 => 0x5520dbb952d2492152c5a8c2512910814eddb08a4e0866dc4ce1e6e64c93db9b4bb708f84baf2d784a5d770a4a14bcb447fdffd541add2ab41782dc641453e963f2ed2b23ea55e613bdb18913bd6531438eb2da8389af75a33f56268339225153369aa4f31c95a622e6c0b082e36920a2e345f442c14d14729fd525229e206dc29186e5426448e612633abdd2470867523c4c7a82398703b226651e722448be92078518b1e20ac6f1dd343ee19b565d91943b97d17b655ee177835fd1767537915437603133a5a3912c26cda12a146701131d254107b046c0f9f7bc20f0569e00d3c54130b1203990a2a95fb09f49f630812d2b4064671b605ae739b01faf53b
  | 6, 1 => 0xd25ff08fcf61b1a7cac8f024ca5f3207c6834aacc68117e6c6330426c62e3ea9c492eaf1bda61440bcc42c3ab90b1695b88e7d9fb28a5633ae1cb33dac1b3a35a9ad1fc7a962e3a7a4e5cfaca16944b89d54de909c0899409b89bde999ffdb2c985a3fee95bc8101944c8af893dd575c93787a549373b4d78c26b56e8c218fa68a42ac838a2be4648a016f8985d4c82285d3f3cd8580329480a3dd05802e5d237b62296b7b57183c77c6a69974685c7d73aa578071dddd5971d784a16d4e52e86c23fc0868fa4e3568cf341767ae6a496787a0be6526ca7765007d2a619201265e0f38715d0ee82a5cb7dc245afa388459fb86ad58e11518582b078f581a250b
  | 6, 2 => 0xf2c01547ebe9d19be3fe4f6be12916b5e02c2911df8881bcda2bf89fda29c5d9d9d1d6f1d92b8a6b
  | 7, 0 => 0xfd6d7d12e8572463d98acbffc872f5e8b88e7d9fb0c2758fa92b7524a4e5cfac9c08994085d3f3cd4a8681084a759e842e36920a1a3d9d911a38d8140c99170a02274ca801faf53b
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa0000011111111111100002aaaaaa2000000004444000044440000aaaa00000000aaab54015401540154028282828282828284444444444444444
  | 0, 1 => 0xaaaa0000aaaa000154015401555555540002aaaaaaaaaaad555444400000000aa00aa000000000141414141555555562222222000000005555000000000000
  | 0, 2 => 0xaaaa0000aaaa0154015400000002a802a80220022005555000055555555a0a0a0a0000000011111111155555556aaaaaaa800000004444111144441111
  | 0, 3 => 0xaaaaaa88aaaaaa88015401540154015400000002aaaaaaa9111111111111111888888888800880141414141454545442828282828282828505050500000000
  | 0, 4 => 0xaa00aa00aa00aaab555400014140000222222222020202055555555444444440000aaaa000000015554000155544446828282aa828282ad050505050500000
  | 0, 5 => 0x22222222202020204444444400000002aaa80002a8000000000000000005555a0a0a0a0808080815555555555540002aaaa2222aaaa2225454505054545050
  | 0, 6 => 0x888888895401540155115510282828282020202000011110000111100aa00aa0088008844444445555555568282828282aa82ad555000055550505
  | 0, 7 => 0xaaaaaa000000000141414141515151500002aaa80002a80555555555500550088888888aaaa88895555555541414142aaaaaaaa22200000000555500004444
  | 0, 8 => 0xaaaa8888aaaa00015555540154015400000000008888888d544554455445544aaaaaa00aaaaaa015555555551515152a802a802a82aa82d555000055550055
  | 0, 9 => 0xaa88aa00aa88aa015555515155555152aaaaaaaaaa22aa25555505055555050a8a8a8a8a0a0a0a00000000155540002a2a2a2a2a2a2a2a0000005500000055
  | 0, 10 => 0xa0a0a0b5555555555551112aaaa222222222225555505000000000000088880000888800001414000014140000000002a802ad555505050505050
  | 0, 11 => 0x5544554455005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x283809241c280174102c08641e28016410540894103850041e38512428089924220809041e385004160448d4182c084410085094101c08640a08084406080804
  | 4, 0, 1 => 0x1e38018410084984
  | 5, 0, 0 => 0x22080862ea4478e00654888048002822600b9d5223c38138a3c10a3875489f040422940200f1d5223c11324a441130035488f04284a911e1c0865223c70138a44101365d488f0468029110084995
  | 5, 0, 1 => 0x2220a8100a50101247548941604028f1c0401d522981014aa9078b0225488b02011a910404e1751e2c09c3aa451020201488f0484028c1e2c0805225010a00a44782386148810058ba88040449d5
  | 5, 0, 2 => 0x222058112a080802e75488f0404928f0400c1d522080ae2ea4568202254402020162a41e089895220898046a3c381007548813878ba8f04049095222012b00aa8407020148a904a00a911e9c0805
  | 5, 0, 3 => 0x483c12b12a444022625440e0200ea8f1c0491d50200f173aa44782620148b0040402911e0491e554201010ca440803c35488f04057a8f0404d9d5223ca8112a4478e14014a020224ea911e083195
  | 5, 0, 4 => 0x223c1006aa44402024955080400ca911e097195223c71300a4410108d1488202011a911e04033522085002ea0078e1401078b1400ea910405917500205811283c0802c7555080404e28f040431d5
  | 5, 0, 5 => 0x723c11300a441011235488f16043291040403851e2058112a45482086547820249ba8f040571d5223010108a3db010075520f0224f2910424c975220401e46a3c70a020148820294ba820248b9d5
  | 5, 0, 6 => 0x1e080bb3aa20100327547822464ea911e09006522200893ca44a020249488f1c0402915a0809b5223c1130caa410108755d0804044aa410080895223c13232a080892e7548824000ba9110080895
  | 5, 0, 7 => 0x222070100a4478e024948a9160422911e5409c51e3810a00a4410100f5488b0224ba8f1400f1d5783c10a00a3c1014a7548a604044a9104044a351e085003aae878e0201478202c8ea9104ac0175
  | 5, 0, 8 => 0x2208e192ea44101245d440b0200ea8f160491d5223c0863ca44402006148a9044c2288042801d51e085123aa4478b1401488f160592bf1e08089522089892ea3c12000754701005cea8f04f801d5
  | 5, 0, 9 => 0x10080803aa3c101247548a90210f29180080805223c10a00a080192e75488f0448ca910224f1750404e173aa44101125d478e0064ea91100401651e080803aa44402021944022600ea8f044c91d5
  | 5, 0, 10 => 0x1e389803aa44113385d428f040402880200f1d5222c09c2ea3c70a0075488f820402911e2801e5
  | 6, 0, 0 => 0x22a4101005d88c71e08089623184020201888f040404562220101002580111e2c08954844781007995111e0809c6223e2020211888f020021e6223c7010075801110089805230c782022595111e0808668444782020192111e080806
  | 6, 0, 1 => 0x543c1010075888f044c01c6223c4022601888f04040346744440202019211100808060044100325d48a91e0a4816223c101012188820200b9d6003c701007555111e080196283c101007580110404e175223c5810071888f102c0806
  | 6, 0, 2 => 0x9a447820201888f0400c9760044401007948cc100808064844782022588a91e080196223c101385d888c1e080806223c14b022580020200b9d57844782026d801110080805004478202494011040400d57844101005d87820200eca6
  | 6, 0, 3 => 0x3c1003275488f9e0808060044581005d48cc1e08089622fc782020187820200b9d62338782020180241e08089500453020201401104040235230c101005d95111e2c0806523c101007588c404040176223c10032759d114c080806
  | 6, 0, 4 => 0x2220101007188a91e2c08062208080125d888f042801d6223c10101458011100808951e3810100758011044c0175223c10100b995111e090006783c101007588d01e080806223c128020195111e089806223c0803879888f100401e6
  | 6, 0, 5 => 0x44782026d48d41e08080622080802f4d888f040405260044101005d400f160401d5223c113007580111e0801857444101005d800f042801d522a4782260187c4040401d67244782020180111e380805223c581007588941e080806
  | 6, 0, 6 => 0x22a478100798782020021d6223c1010075ab111e0808062354782020188a91e0808061e080801275888f040021960044781005940111e080865003c113007552111e0809c600440803c5d48cc04040176223c10012658782140401d6
  | 6, 0, 7 => 0x7844402020180111e08500500444020065488f1604004622201010075888f040491d6003c0803c75660f040401d60045482021148a9100808060044101125d488f1c080806003c1010075488f0200f1d6743c101007588cc1e0809c6
  | 6, 0, 8 => 0x230c402020195111e1c0806227c782020188820200ba36223c10a0201888fb008080600201010075400f040491d5223c101015d888f044c0046
  | 7, 0, 0 => 0x4478b0201488f88080806003c10100755e111e08080600447820065488f040401d622a47820201801104040175223c1010071888f100808060044402020140111e0401e52330782020180111e0808057444782020192111e080806
  | 7, 0, 1 => 0x223c101001180111e089805
  | 8, 0, 0 => 0x111e080805
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xf3c0806f4840ffc8006e0840fe080ff3c08cb1f0626f484b
  | 0, 1 => 0xfe08f0f3c0ff01f7ffff4800f3c000b1f0ff6f4800fe0800
  | 0, 2 => 0x1f70f0c3f00f3c008fe08ffb1f0006f48ffffff006ebf44
  | 0, 3 => 0xffc8ff0c3f730000ff90b7b46f4808b1f0f64e0f9d4e0f00
  | 0, 4 => 0xf3c08ffe08606f4842ffff4b01f700fe08f4b1f763b1f060
  | 0, 5 => 0x90b72090b700fe088000000fb1f042fffff0ff48fbfff862
  | 0, 6 => 0x4bf3c0cf4e0f0900b7040c3f4390b7ffb1f073fe08fd
  | 0, 7 => 0xffc800b1f06b01f70cffff8c6f48fbffff62ffff4001f70b
  | 0, 8 => 0xff48f0ffc88c0000b4ffc8cfffc8fcffff6bf3c09dfe08f3
  | 0, 9 => 0xffc8ccfff8fbffffcffff8f2fff8620000f0fff86b003703
  | 0, 10 => 0x9dfffffbff484bfff80001400b00070d000073fff862
  | 0, 11 => 0xffc88c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc3828c2b594bffffff280040fc24f0c3828c3870622b594b
  | 0, 1 => 0xfc24f0c3828c03db0fff7dfbc3828c3870622b594bfc24f0
  | 0, 2 => 0x3db0f3c7d73c3828cfc24f03870622b594bffffff288244
  | 0, 3 => 0xffffff3c7d73000000d4a6b42b594b387062c78f9dc78f9d
  | 0, 4 => 0xc3828cfc24f02b594bffffff03db0ffc24f0387963387062
  | 0, 5 => 0xd4a6b4d4a6b4fc24f0000000387062ffffffff7dfb387062
  | 0, 6 => 0xc3828cc78f9d0082043c7d73d4a6b4387062fc24f0
  | 0, 7 => 0xffa6fc38706203db0fffffff2b594bffffffffffff03db0f
  | 0, 8 => 0xff7dfbffa6fc000000ebdbcfffa6fcffffffc3828cfc24f0
  | 0, 9 => 0xeb82ccff7dfbfffffffc74f23b796b0000003b796b005903
  | 0, 10 => 0xffffffff7dfbfc74f203590b038b0d000000fc74f2
  | 0, 11 => 0xebdbcf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 89 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 89 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 89 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 89 then wireAt i else 0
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
  | 4 => 8
  | 5 => 139
  | 6 => 174
  | 7 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe2538b79aacaef53526b4ec645c12d5f2698c9e4217f3ab82116f6790bb1f1ba
  | 5, 0 => 0x4d2012184c93db9b4bb708f84b2642954abed99b4a5df82d482203a63bdb189139f429603800699b36152b5634ec9e0833bd75e8339d4547338071d931ed9f0531cca9f430abf9e2300ad86e2fa0ef942e83b61b2e36920a2e1b71dc2c14d1472a685aec2775165126d50a9d2640087c2583e21c24f3c32c2446d086226651e7221290ae1b7e081a1a3d9d9119d4c67b19672b1d18a8bded18044fc917f23f00179925ea15c22ec6132b82f4132b623c117fa3d5107b046c0f066df00e910dd50c99170a0bd6997d0ac27d800a97b53a09f49f6308ef65ba07ff8c3a07fa30c8062b4aad04d4737d038ba2ac02794a4301cbdcec01b1090d00f1557d00ec874e
  | 5, 1 => 0xcf92e45dcac8f024c938923dc6330426c492eaf1c0c0bd6bc0bde723bb0d353cba626884ba459516b976ac6ab2fa5377b0476fefaf2db92cac6d150ca9a85b4fa92b7524a8f08073a1f1117fa191237fa01a1a5b9d3462e599a5797d985a3fee97baa5199739c82995bc810194a60a9f944c8af893787a548dd2e3aa8cee669b8a42ac8385d3f3cd8580329483639513802e5d237b5fe0e67a5296a378a42ebf77ae751e767031ce74184d4771ce493f6f3687ad6d5f90896ac8e4b768cfb5286657cf19663afbab6600b9dc62c5624061920126613e3fed60d5fbae603208f35dc8ac705b4bc151595b8f7f58a2f14957346178571dee3f5520dbb952c5a8c2
  | 5, 2 => 0xe8572463e7bec0efe4537499e386c55fdbffe384dbe31016d98acbffd86d76abd6e65458d67e1019d530cd1b
  | 6, 0 => 0x4236b40841c788de40d4c2e93d28e42636fc7e4e344a9d853430462c3330c9512d8b32a72d4f1bbe2bcc83902bbf7ee42b28e93b2957f7c728d6cd9d27dd5e9b26d2e27b244abdba23e0f2e022dd9ca420b8053b20995310205b18571f7fc63a1f7c0f2b1f0af8121dec13431c40c5291b5608241abf16cd1a9e1ee91a3d9d911a38d81418c456a217f6f5f717ed39a715d62bce1355d8d1133c174a12ad228511b6feb8106662df0fda308c0fcbd32f0df60a700de22c090d746cc50d603d620c99170a0bd1c6850b5e997d0b281df30b085aea09354324083efdbb0838bf6e06c6225404ef2b3004e11b64040787cf02587f5e02274ca800ec874e0043396a
  | 6, 1 => 0xa92b7524a6ce19d9a5170262a4310341a403bdbd9ec973069eb9aac299f2e1fe984e124b983a311f9564aadd9560467f915cd8778f166cc68c8082e88be7ff488b32a04a8973a603889565868759c82786e7a183861b12ef830851cd8176b9758159b52980d0325e7f6bd04d7db42a847b5fe0e67b4d420b7800731176a859d5761d2a19725c7890709df2ce69f158c168e5567067f615726735fba766a0421165eb53236505540262a5bcad616ad6cd5f32b75e5e5d17965dce554d5d17c2825c4358d9586bdc5854687809528e11454eaee8914d54d3a94cdf4d914ad47ae34a8681084a7d49104a759e844968b5bc48e9f6c24853ddc145093d404255803b
  | 6, 2 => 0xfdfd34e7fd6d7d12fc761294fc0dce55f9219bcdf5fbaaeaf424b3c6f18e07f4ed2bffb1e8572463e36f554fdde55a01db93678edaa5b390d98acbffd88a11b3d86d9421d70f1a9dd6177c6fcf19019dcea83d2cce8156b5ccad6bd0c872f5e8c79a7315c61350c2bea2891abe66fc16bd4a6355bcda4e93bc7c23c6ba626884ba459516b9f95920b9f5ec8eb9d7929eb6cffbabb6cb362eb65c94dfb548d958b4e09519b0c2758faf9bf0daaf93ea70ac41e629aa6ecab7
  | 7, 0 => 0xf9219bcdb9f5ec8e8159b529616ad6cd5f32b75e2957f7c720b8053b12ad2285
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x10440800c410000018400000210000310408000610200038408000e10000018404008010100000000000a1020002840400c010000000004000a1000032040800021010021040400000030000840800c81000000001000c01020000000b20c02008021080700c8200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x884010420
  | 5, 0 => 0x7ca237260d4a56f439cd18d6c5ad454a0e631483
  | 5, 1 => 0x6a165ac6865b58d4320362e729966542e452a070
  | 5, 2 => 0x716921c465229b29ce14a564f83de69b523736ac
  | 5, 3 => 0xaaeb440dc388da62c471195ed7969148d08ab1a0
  | 5, 4 => 0xd15899714a534
  | 6, 0 => 0x195c334703194ad88ef41b5af5ae34b0c7118c71
  | 6, 1 => 0x1a0bab2c701d10d70d8d1d8718a0914172342c71
  | 6, 2 => 0x6c10589463ab6111951a8a2316b503420a581626
  | 6, 3 => 0x18ead18c6c68e358b5b01a23bbe0c88a4b189c65
  | 6, 4 => 0x8c6638b4b1a46d7ac7311c46d1d5a3bb63188e2d
  | 6, 5 => 0x328d446d18e2388d6c
  | 7, 0 => 0x18e3168e23
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 1 => checkCutEntry dom_50 roots_50 5 s ws hint
  | 2 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 3 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 4 => checkCutEntry dom_46 roots_46 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_160 : ∀ i, 160 ≤ i → i < 168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 160 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 168 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 138 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 138 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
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

def isoMv_61 : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]
theorem low_61 : Lower dom_61 roots_61 goal_61 6 :=
  lower_iso isoMv_61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 3), (1, 9), (1, 17), (2, 3), (2, 34), (5, 7), (5, 21), (6, 7), (6, 38), (15, 7), (8, 9), (8, 40), (13, 9), (10, 11), (10, 42), (15, 11), (16, 17), (16, 48), (18, 19), (20, 21), (20, 52), (29, 21), (22, 23), (22, 54), (31, 23), (24, 25), (24, 56), (29, 25), (26, 27), (31, 27), (32, 34), (32, 40), (32, 48), (33, 35), (33, 41), (33, 49), (50, 34), (36, 38), (36, 52), (37, 39), (37, 53), (46, 38), (47, 39), (44, 40), (45, 41), (46, 42), (58, 42), (47, 43), (50, 48), (50, 51), (50, 54), (60, 52), (61, 53), (62, 54), (63, 55), (58, 56), (60, 56), (61, 57), (58, 59), (63, 59)]
def r1sG : List Nat := [1, 1, 1, 2, 2, 5, 5, 6, 6, 15, 8, 8, 13, 10, 10, 15, 16, 16, 18, 20, 20, 29, 22, 22, 31, 24, 24, 29, 26, 31, 32, 32, 32, 33, 33, 33, 50, 36, 36, 37, 37, 46, 47, 44, 45, 46, 58, 47, 50, 50, 50, 60, 61, 62, 63, 58, 60, 61, 58, 63]
def r2sG : List Nat := [3, 9, 17, 3, 34, 7, 21, 7, 38, 7, 9, 40, 9, 11, 42, 11, 17, 48, 19, 21, 52, 21, 23, 54, 23, 25, 56, 25, 27, 27, 34, 40, 48, 35, 41, 49, 34, 38, 52, 39, 53, 38, 39, 40, 41, 42, 42, 43, 48, 51, 54, 52, 53, 54, 55, 56, 56, 57, 59, 59]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [69540872651523]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 22
  | 6 => 251
  | 7 => 782
  | 8 => 286
  | 9 => 22
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdfc64c78cfbb456bcbba5e02adfd494e7eb3391a65667d395b3d47074e06ce154dea96034a1b14aa45ed4a0f437491ef37f3fdd832b9ee4528796e6e285d188d243488c522c2d4bb22b3d197087afab20805966202474759
  | 6, 0 => 0x2c48d1f82b5aa06b2b34b8ce2a9bcaec29def72c297bdf50296c0c7b2840052d27d54278279cdb15275f38d526d61364269d7c3d24f1132c24544bc224495d5a23e9890d2375a155227c245621db592221d12717216bb3ed1d1e81381cbe70c91c1781fe18a125851785d8e616275c6615e23175151d41ab150a53e814584d9e13a86d5c1386a4b612f0cf3111f7526c11976f01111ec11510bd46880fc78b5f0f71b38a0f4bcbed0edc51030cf47d470cf202f50c4940b50bc5d86b0b78dad80a1cdbac0921a83f08f80c4308819e68085d874a07aaada1068174ff06122c3c05f030eb05cff2a205741486044ae99e03ac956c033b5af2029d497000dfd6db
  | 6, 1 => 0x55bf533d53f2d5a053b9d84452525774524bb3be51d64f6e5156e1d650a899ff4e8003dc4e1ba2aa4e06ce154d6cfb754c6e027c4b5914274954500748b5a3a247f43d9847079daf46939ca0466eca67464a84314646fbe645d13f1e44e763d144c5942c44404b20438e3454430cc6d7416cd29340d7dfe440bbec003ff9a1b63f08cace3ede31f23cec1fbc3cc314813cb5c61e3983d5a038481ae43842614037cc815a375fb4b03682266635e0a53135d0a87435c0df8135981dbb35981c3534a70ec133ea1fb73374161432b8271a328825cb323af0953037a9f73004ab2d2fe2a5d22f7027462f487a702e84d20b2e8190202e5ba8832e48a35e2d516cd8
  | 6, 2 => 0xa1d36498a13e831c9f50dc659d32da799c3497629aaa84a99a124aa09991f5bd981afcb597ba23a0965d7749958a412c954a6e27930055e39273af9391190b998fac0e9b8e3b1e098dfdb80b8d27d9ad8a69907e893c20428751d234847caaeb8473d3038409f165820a7ce080dd04b77fd3e3c57e42dbef7cd27e517c0bbf237a276daf79938201776c3dcc7604838d7360700c6f19cf546eff6a206de298916d430a7f6cc125f86baff4a669b5ace167962fe86692105c652f9cff6509b56263a7a86a6355945d63206a9e6271de9160ff917360f898fe5ed049595bc5a2b45bc49eac5ac99c4759b350ce58e823a6589eb2ff56eea39a56e60cf5565b9eba
  | 6, 3 => 0xfe6dbfddfb4631d8faf57bf6f9e1699ef9db53acf8918ed0f865a870f5ef9a41f58ca352f382c952ed78bca9e4864162e3b205e3e276fb65e1adee9fe132e36fdf58ce1cdce976efda91e9c6d7319e81d69167abd537fef4d364b57dd19dd96bd14c4589d0090e5cce773a63ce021f44cded990ecd40329acc1d54f1caf8b44cca879492c972ea0fc778dd53c6f8e425c6d2db18c5b909fec32215d5c1b678dcbe88b818bd8d858bbcae9b17b8e5d0ffb6ce3787b59828eeb591aaceb469dc0bb3e8d41fb2b9a0e0b24b1d6cb1971d28adc6ff21ad17f659a9fe5eb6a9f47c83a9ba174ba564b6ffa50e0013
  | 7, 0 => 0xc4940b50c2ce1d90c0ace360c0824ce0b84c7920b6329f90b4da98a0b25a32f0b21762a0afbc18e0acbec790ac88dc9098fad67096bda97094b3c8b08f576a908dff9df08dc7c7b085d89430813fe0707f9bbbc07ba5817076883d9073978dd072c597806fc9d1906f81642069670260681796e067f5423067a710506509fbd060d422205ae41d00588a65a05841f8304b8df73048a7b49045b01ae0435f9d40434f8930412892803a44c36037cca6e036dd0ce035cd64b035a89b90340b1c90310e3ae03046bcb030096a102f2171002a7b4b802a02b5602725d1002340026022f20ca022ad7e00204f043019cecef010d96c10108962d00dfd6db009ef093
  | 7, 1 => 0x18dc35ed1877a0d61875ffcf186a793617d2d850177cafdd17780738176286c91738daf8172dad1d1715d9a616e1f1df16dc889c169a56c71678f51d1652c79415a986b5159afb221537748b14dd65fc14b2edb714a8fff31489169114507e22141a845b13a4e2e0137d6118135b20631357a6a313117a5812ff721112d0375912a6cce112a08fbc123cfacb11fd9cba119d839911855ffa1172c20c10e6535d10a2a7b61089fdd7102e9895101d4a880fcaeb580fb1c00e0fa5640d0f79a0070f69cedf0f6494430f57d5800f1573e00f03898e0ec245a40eb7a5e40e71adc60e5bc9c00e446c480deb0dd90db1ca2e0d99a68f0d6d0fc20d3688c60c4b5ed9
  | 7, 2 => 0x25d3dde025745cd5251a867f24f4b51424d27e1924a1c2b32468f126243001ee23c2653923b53614238862232380a468235b4a07234a854e2347393922eedaba22b3fd14229f7f13227f18db226cb2e12246ca6e22294b9c21b361e62164eef32135e7f421294e6320de3c4c1fff2c111fed371c1f8222ea1f7a36b11f45c32c1f345b301f26afa41e9b5fa41e7b2fa21e5af31d1e46539a1e166e5c1dd45e7b1dc421431db90d3c1da5711c1d9a3d391d715cbb1d453b431d356e891cd5774a1c1f10511c10ad941c0f095e1b5019091acc83231a8a71081a889efe1a8610321a3a645d19ea819d19e7c7791985a35019601362192edd0b1920aa4e18f60d53
  | 7, 3 => 0x36625d11363bfdcc3624de7235ea5762351b735534a8d18934373204342174ef33b5ccbe338f84533377955833561a5f32b493be32345cc931d3d87d31ce21a6318c9d673165859d311abb9b30c173bb30ae44dc30737dac306e52a9304b7899304775692fcd65642f6eea742f611e1c2f4659d62f2072392da28b362da0e3fc2d8de9712d87a40e2d6b837e2d5a60a52d49a9cd2cf27a232cd0bd6b2c73f4b02c0941f22bf70fec2b619db52b48ca822ab48fad2a900ce12a8df37729f52f63298cc52b298639fa29570d862922a0cb287ebe0f2840052d280e2a0a27d54278277bdb5f27621c9426da4a5a26cc139d26adb1c2269aed712640f1a42607f10e
  | 7, 4 => 0x4563be0944d0f1d544d06d7444a9683344a7a56b44838096447ab3c4446932434461d9b543f46fa543232af74323057f42fc4cd142e3b17442b270d0426b269d426b061041e4d91741afc3b741581e36412226cb410d402040bed67040aecdec40076d2b3f78f0903f4436e83f1033cb3e4190b83e0a7d053de785bc3ddb2e7e3dba7ca43da17aa63d88c68e3d75345c3d2f864d3c748b5a3c5c15523be25dd13b90129a3aa8c61c3a47448e39bc61df39a2c6b0399d7968396cbcb338e23dee38cfba6638bfb30d389ae8013892c82c388d58c638874de5381b22b537d5595737767af4376922823763eca2372d99333709a16936d7a0253688eda5366673c7
  | 7, 5 => 0x5701478056c536535678ff185674a4365616d40055fd9ae555ed9ebb55db87425518053854eab43454a74545546806ba5431900e53c9954d53855c3553520f635343463253162f4252f5ff405225069651efcdd75132a92b50df6f11508be4124f44cd924f31d25e4e8a1c5e4e830fe84e7408034d39c14d4cf270744ccf31274cb51d4d4caa65bb4c72686c4bb9cae44b90a9444b8838d24b6ac1a74a8d71754a7583b04a59184249ba1ef249b6a8a5494eee9648e5964248d31d3c489f5507489b3690484f5e01484943a947d5f00147c03403479beaad478b528c4716131846fb81d546dc8edc46a68bd74689ca4546506cee46068db145e1c22145d51732
  | 7, 6 => 0x67d6103f67d463bd679c444b6701de2a66e684f366d010996629ad3e65d16b5a6567228b65189be264deb8b264c9530b64b22abc6438de8863c101e163a920e4634f686a61e6531c61b67e416150ad3e60be7b1a60546bb660277088602380a05fa292195f7a3fc15f0adc7f5eab01615e6f3c055e08f0c15db134015d47866a5d285faf5ce7f79e5cc38d835c8a6c6a5c401e005c19f0375c09e5275baf00195b8e86565b0341435aed00eb5ada5d055ad1c6605abdf96e5a62b9775a012c39596f84b25952454c593ca644592b8f3c591abfc05905151058e1661658bed5f158958aad5892feb0588bcc825836740857d3cd13579ea3ef5772389e573941f7
  | 7, 7 => 0x7b538db47aed31057aed19b07acfe35f7abe34c47ab814647aab060979bf7ada796df86e7919337c78fcbb2778d4bbd878cad40378a4ec6677636cd87748691676e194e676a1767776585c7975a291bd75538ec174eaa35274e927f074667a76742bf2db73bf068672d27f2272b5bd0c726d7be071f48d9b71ed7ac771ce51fc70a67c8f701cc981701307246f4515e16f256cf66ee2efb36ea337256e9628ca6e81c2756e17dcc16e1290706e0f18716dd158ec6c497fa06be4b0036bd179f16bac122e6bab92546b86ac8e6b04926d6ab77dba6a578bfe69ff26ee69cd2bb869c7c22e696d61c4695eb7e7691f4fc268c165fd689348fe6843d321682016c4
  | 7, 8 => 0x8d27d9ad8d270bf78d21c4c88d0910be8d0058b08c69c5598c4bc2088bfdf68f8bd0db288bbd00738bb8986c8b3d8b9f8a5f6aff89f8cd1789d5295489cf5ccf89447cf7891dc37e891cfb2f88fd51d188f7006b88de8d8188c8994f88b1146f88aeeafe88686456885182ac880e49bf87db361187ccdf01874d6d9a86bcd8c886b3974685f6364b858145698518f4ed84f30d5084b4421184a323a583ef7ca683bf9d3083782aca82c8abd682c1dbc281c81428818d515c815692af811f7aaf810860b28052df727f8e61347f1f214d7f057d277e82591f7e7799a57e54b33f7e18736b7df590d07dc9be347dbfefbc7d51e64f7ce874927cbfe0a57bcdb00d
  | 7, 9 => 0xa13a1999a11dee6ba0e761c0a01813639fbc48a09f8ab25e9f5484539f25d4119e6c35719e38bfc69e34123b9dc831f09d7e1d789c353fbf9c1925de9bf490b69bd1f0489aa0a3eb9a7db0719a4fee099a4d065b99158c8598fb2ee398dafee19878ebe6986e9d949823f08297e636dd97cd75ab97a78e0e977e165c96e8f5b596a6ffae965e1c719460b7ed93d2f30f9339d750929c4b019272fd9392628bba91a8558f917380689168d97390f2d95f90e0ac4f90cc3ae190888375906c1d3a906455ac903d9d909023f8729010fc2a900a9ec68fc7068c8fa753848f21ba9d8eeae1328ed026018e949c868e871d938e7cad3c8e7933f28e244ec88dbaefa2
  | 7, 10 => 0xc10848d4c034e671bfc69d88bf2ba30ebe81dad8be6feb27bdfcabe7bcd29b33bc273bb5bbb7ed4ebacb737ab9bd2acdb8f3ffedb8bed246b8b11220b88c177bb7e895cdb79dad1bb722ae07b6416465b58c352bb57921ddb505bd53b43bd5ceb34114bdb2b0eb5bb25d0781b19b6037b114c8a6b103afc4b072c610b02b3d8aae38646badcfc4e9ad883a83ad1cd57ead13d4faac1c9e3aab89b44cab60e860ab4f5226ab21c2c4aad34cebaa9caee6a9a62915a8e4e9b7a8dd013da8af0aeda8a10265a854fecca824872ca7cb52bda6ba0801a6a4c3a1a60ee697a6020892a5494fcda4b1bb1aa3593dfda3403dbea3242723a2b99d3ba291fadea180be63
  | 7, 11 => 0xf17afa05ed6695a8ecb85c84ec545cdae94d38a1e8299c47e7b31aaae4e56094e4a60a0fe35e09c2e1ebb5c1e14f30dae12eb717e0f9a729dec5a67fde2bfd43ddb8ba2ddd2a57c9dc614b03dc103831dbb90d6cdb86b5ceda477606da382011d9be417ed989d108d982ac50d78ffe98d750dc1dd726f36dd6ea3ba9d691229fd4021e93d2504095d212992dd0060af8cfae9efdce85c703cda31571cd2b834dcb5303b3cb1448c4c9aae1b2c994a066c940c14cc852a191c7f80681c79a7740c751a4a6c66dd0f5c5c6d606c5a1fadcc510e8bfc50c3dc9c49030a6c427d01bc3aebdd5c3643b0dc2ff2446c2377d54c21c4585c1d69669c1505bacc13e943c
  | 7, 12 => 0xfe5d80bafc1f9a8bfbb0aca9fb2014c7fa96abd6f9e1699ef9db53acf855edcdf7f92512f684d3e0f5f98e3cf54ce8eff4e68e14f39f176b
  | 8, 0 => 0x21a4c6a7208dd8be20640ac41ecf60e01e762a731dd9d3ac1dd63b081d715cbb1d6150f01d0dc38c1ca951811c4e11bd1b4d3f551a8610321a64ae8818eefd5018dfd7d5188ce574182f2deb1735a80f168aa1d416146e5d1365597211e47d9c11855ffa1147ecda10e583f80ff3de390eb8ce0b0eb7a5e40e6f364f0d0bcd0f0ce130140cc835e60becfe910bbdfb110b00fc670acdb5370acd14a00a9ff33e0931741d0820b1fe07fe4293079005a10787f53e076883d9074643240739549106fc9d1906a3543f0697c630061ada3505babcd80588a65a055de4cd0542a19d045c266a0419bb56039086ce038b837e0354f1a002eeac4f025cd08701b92974
  | 8, 1 => 0x51b779945182bcc050cabd51505e21d74d2d8f574cd14fad4bfb90ec4bdbdedc4b770bf74b41f44648be5f66486da4f448097d0047f781f847e02910469e2a3b456958aa448962ae43d1633f432ff0534118194640171a6d3f7bcc053d8e844e3d739dd13cf1cf703cbb73d13c7912313bc112c23ba9610e3b0135d93a795859390c547338948af4386ffe9837341bcb3727e7be352a2743323885a732276d6f318c9d67316f6e0031461a10305fae1b302e58b22f3483ed2eb006fc2e42e6322d0a40cb2c7270a62c3b72f42c0645762ab7cd082a2246d827a0ef7f2732f2a4269fb67f260e09592550a85e2459756a244892012408d91d2390929223317c97
  | 8, 2 => 0x7ce874927afb30307a97eedd790417ae77aabff177974a1f76a176777644adbc75d970d37388183c726d7be0724c04e87216c93c7203962c70855e687015d47b6ffe420e6fcd5ef96ea337256deae0596daa9d9b6d591b2f6d1c516d6d1b3e5a6cb5f6c46ca0d72b6c84b6206c3d6bed69bd24c56952dbf669167c386794da4f64b7f462646bfa5263fddfdd6346a56261b53a8e6148c04461333fd560fd3b1f60dd09a25fbc9cb25f9ab9845f7a3fc15eeadc2a5ea9b2d95dd0ddaa5dd0b3515d3dfeb75d285faf5d18de3b5c7785ed5bbf867e5aed00eb5aac02b65903bea35892feb0573dc8ce567d201a55db8742559bd678551e62965362eec6525a5ec6
  | 8, 3 => 0xc14bd24abd8fbf92bd677566bcead9b8bbd44f38bb70237fb4da7167b3f56587b2f008ceb119547cb0f4c0c9aebf0656ad91e280ad1063e5ac90fad9abb70c28aabdf950aa2524c2a890cb93a5cf2b97a525d304a41ffa6aa3403dbea2eb78cca1b6e9d2a0ed7313a0c242fba0b3da36a06808d49fe78d0c9ebb6d409e38bfc69d914bd69ce6e84e9cc6b84c9c0fa9ed9ad42e4299028b6a98d28261986a0277958a83f09558f1de9429d14e93c8e8e9933fa71491be052b91a6a90d8da911578cb46a808bb8986c896cfed4893a999187db3611877305848560cba683df29bd825e11d281a612638166f3aa813d9fba7fe919507fbb106e7e798a957cf7e8ac
  | 8, 4 => 0xfd5b111cfbff20c8fbe4de7dfa6a76e4f938a25af48a1354f225b7d8f1383044f0401645e3743585e1f4a98edae2c09ddad5f514d4195d03d22cdd31d19d980dd18ecedcd01bf624cf1b951dcedbed26cec95c87caf033bbca61fb61ca050c3ac79a7740c6eaddb1c50964ebc4209fdcc31dcb29c2cd7433
  | 9, 0 => 0xe76204e2e5e062f9d5895178c9b9d25cc6b92d9ec2d4d0bac17b78fdb77b56a7b686afd0a98d55bea17d0541894c85118649cb3d8591cbce826544007a30672770706f8b6d0235a36106611b56dc861b3fe6b3ad00b358a7
  | 10, 0 => 0xeb4dbe4d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00cccccccc333333330000ffff0000ffffffffffff00000000ff0000ffff0000fff0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaa3333333333333333
  | 0, 1 => 0xcccccccccccccccc00ff00ff00ff00ff0000ffffffff0000cccc3333cccc333300000000ffffffffcccc3333000033333333ffcc3333ffccc3c3c3c3c3c3c3c3
  | 0, 2 => 0x3333cccc3333cccc0f0f0f0f0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0f0fff0ffff00ff0000ff00ffcccc0033cccc0033f0f0f0fff0f0f0ffffff0000ffff0000
  | 0, 3 => 0x3333333300003333f0f0f0f0f0c0f0c0ffffff00ffffff00ff000000ff00ff00f000ff00f000ff00ffff3300ffff3300cc33cc33cc33cc33ffff00000000ffff
  | 0, 4 => 0xffffccccffffccccfcfc0000fcfc0000ffff3333ffff33333333330033333300ffffffcc00000000f0f0f0c0f0f0f0c0fffff0f0fffff0f0f0f00f0ff0f00f0f
  | 0, 5 => 0xffff0000ffffffff00000000ffff0000f0c0f000f0c0f000ffffffffff00ff00ff00ff000000000000f000ff00f000ffcccc0000cccc00000000333300003333
  | 0, 6 => 0xcccccccc00000000ffffffccffffffccf3f3f3f3f3f3f3f33030303030303030ffffffff333333333333333300000000ffff0000ffffff00cccc000000000000
  | 0, 7 => 0xffff0000f0000000ffffffffffff0000ffff000000000000f0f0f0f0f0f0f00033330000333300000033003300330033ffffffffccccccccfaaafaaafaaafaaa
  | 0, 8 => 0xf0c0f0c0f000f000ccccc0c0ccccc0c0aaaaffffaaaaaaaafcfcf0f0fcfcf0f0f0f0c0c0f0f0c0c0ccccccccffffcccc0f0f0f000f000f00fffffffffffff000
  | 0, 9 => 0xf0f0f0f0f000f000000000000fff0fffbbbbbbbbaaaaaaaafcfcc0c0fcfcc0c0f0f0f000f000f000cccccccc0000cccc0f0c0f0c0f0c0f0cffff0000ffffcccc
  | 0, 10 => 0xff000000fff0c0f0c0f0c0f0c0aaaaaabbaaaaaabb4444444455555555fcccfcccfcccfccc00000fff00000ffff000fffff000ffffffffffffcccc0000
  | 0, 11 => 0xfffffcfcfffffcfcf0f00000f0f000003333ffff3333fffffff0fff0fff0fff0f000f000f000f000f0f0f0f0f0f0f0ffccccffffccccffffff000000ff000000
  | 0, 12 => 0xc0c00000c0c0000fcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0000000000000ffff00ff00cc00ff00ccffff000033330000fffff00000000000ff0fff0cff0fff0c
  | 0, 13 => 0xf0f0f000f0f0f0003300ffff3300ffff00000f0f00000f0ffffffcccfffffcccfffffffff0f0f0f0f0f0f0f000000000000000000f0f0f0f0000000000ff00ff
  | 0, 14 => 0xf0f0f0f0ffffffff00000000ffffffcc0f0f0f000f0f0f000303030303030303ffcc0000ffcc0000cc00cc00cc00cc000000ffffccccffff0f0f0f0f0f000f00
  | 0, 15 => 0xfafafafaaaaaaaaa0000ffffffffffffff33ff33ff33ff33330033003300330000f300f300f300f333333333fffffffffcccfcccf000f000fffffffff000f000
  | 1, 0 => 0xff0cff0cff0cff0cffff0000ffffffccff0fff00ff0fff00fccc0000fccc0000f0f0f0f3f0f0f0f3ffffffff00ff00000f0f0f0f0f0f0f000000ffff000000ff
  | 1, 1 => 0xffccffccffccffccff00ff33ff00ff33f0f3f0fff0f3f0fffffff000fffff000ff0fff00ff00ff00f0f0fffff0f0ffff000000003333333300003f3f00003f3f
  | 1, 2 => 0xf0f3f0f3f0fff0ffccccffccccccffcc0000003300000033ff00cc00ff00cc00f0f3f0f3f0f3f0f3ffff00ccffff00cc0333033303330333fcfcf0f0f0f0f0f0
  | 1, 3 => 0xf0f0f0c0f0f0f0cff0cff00ff0cff00cc00ff00cc00ff000f0c0f000f0c0f00fcccf000fcccf000ccccccccffffffff00000000ffccffcc3333003333330033
  | 1, 4 => 0xffffff0000000000ffccff00ffccff0000cc00cc00cc00cc03030f0f03030f0fccccccccffccffccffffffff0c0c0000c0c0ffffc0c0ffffffffffff00000033
  | 1, 5 => 0xffff0000ff00000000000000ff00ff00ffccffc0ffccffc0ffccffccff00ff000c0c0c0c000000000f0f0f0f00000000fcfcfc00fcfcfc00fffffffffff0fff0
  | 1, 6 => 0xfffffffffcccfcccfffcfffcff00ff00ff00ff0fff00ff0f0033333300333333ccccccccc0c0c0c00000cccc0000ccccfffffff0fff0fff0ffffffffffffff00
  | 1, 7 => 0xcfcfcfcfcccccccc00ff000000ff0000ffffccccffffcc00fffcfffcfffcfffcffff0000f0f000000c0c0c0c0c0c0c0cfcfcccccfcfcccccfcfcfcfcf0f0f0f0
  | 1, 8 => 0x3300ff003300fffffffff0fffffff0ff00ffccff00ffccfffff0f0f0f0f0f0f0f0f0f0f0f00000ffff3030ffff3030cfcfcccccfcfccccffffff00ffff0000
  | 1, 9 => 0xccccccccff00ff00ff000000ffffccccccccccccf0f0fcfcf0f0fcfc00000000ffffccccfffffffffcfcfcfcffffccccffff00000000ffff00000000
  | 1, 10 => 0xf0f03030f0f03030fffffffffffff0f0000000ff00ff00fff3f30000f3f300000000ffcc0000ffccff00ff00ffffffffcccccccccc00cc00ffffffff0c0c0c0c
  | 1, 11 => 0xfffff0f0ffff0000ffff0303ffff0303ffffffffff000000ffccffccffccff00ffccccccffccccccff00ff00ff0fff0fffffffffffccffcc00000000f0f0f0f0
  | 1, 12 => 0xffccffcc00000000ffffcc00ffffcc000000000000003333ff00ff0033003300ffffffffffffccccfffffffffcfccccccccccc00cccccc00ffffffffcc00cc00
  | 1, 13 => 0xffffff00f0f0f0000f0f0c0c0f0f0c0c0000000003030303ffffff00ff00ff00fffffffffffcfffcccccccccc000c000fffffffffffffcfc00cc00cc00000000
  | 1, 14 => 0xf3f33333f3f33333ffffffccffffccccfcfcfcfcfcf0fcf0ff00ffffff00ffffffffffff0000ffff3333333333330000ffffffff0000ff00fcfcfcfc00000000
  | 1, 15 => 0xffffffffffffcc000003000300030003fcfcfcfcfcfcf0f0ccccffffccccccccffffffff33330000f0f0fffff0f0f0f0ffffffff00330033ffffccccf0f0c0c0
  | 2, 0 => 0xffff0033ffff003300cc000000cc0000ffffffff0000f0f0ccccccccfcfcfcfcffff0000ffff0f0f3030000030300000cc00cc00ff00ff00ffffffff03030303
  | 2, 1 => 0xffffff00fff0ff00ffffccccffffc0c0c0c0c0c0f0f0f0f0fffff0f000000000ffff0000cccc0000ffffcccc000000000f0f00000f0f0000fffffffff0f00000
  | 2, 2 => 0xccffccffccccccccf0f0f0f0303030300000f0f00000f0f0ff33ff00ff33ff000000ffff0000ff000000cc000000cc00ffffffff00003333cccccccccccc0000
  | 2, 3 => 0xffffffccff00ff00ffffc0c0ffffc0c000000000ffffff00030333330303333300000000000f000f0000ffff0000f0f00f0f0f0f0c0c0c0c00ff00ff00000000
  | 2, 4 => 0xfcfcfcfc030303030f0f0f0fccccccccccffccfff3f3f0f0f3f3f0f0f000f000ffffffff3333333330303030ffffffffffffffcc0000fcfc0000fcfc
  | 2, 5 => 0xff00ff00cc00ccfcfcfcf0fcfcfcf0fffffcfcf0f0f0f0ffffffffffccff00ff00ff00ffccffccfffffffffcfcf0f0ff00ffffff00ff00fffcfffcf0f0f0f0
  | 2, 6 => 0x30300000303fffffffcfffffffcff33ff33ff00ff003333303033333030f300f300f300f300ccccc000ccccc000fffffcfcfffff0f0fffff0f0ff00f000
  | 2, 7 => 0xf0f0f3f3f0f0f3f3ffffccccff00cc00fffcfff0fffcfff0ff330000ff330000ffffffff00cc00ccf0f0f0f0fffff0f0ffffffccffffff0000000000000000ff
  | 2, 8 => 0xff000000ff00fffffcfcffffccccffccff00ff00ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x38541e0102a8100e020600542002030041ca0401030020e50804c280f00a840260200801408070104802a04018441e0150801c100105a8081e010703540e020600416a0403808140150201c040104a8100e080081540e02030040aa040180802005
  | 5, 0, 1 => 0x8020085c1ca04038300216508008320105a81c1e010b03543007078042ca04038042e165
  | 6, 0, 0 => 0x1781c1e010b0b9820071683c020b616040561407805808020780454056020085201070a1808270389802166020940e020089184610038881e016020400e140080180821038801e0160380400160282d80807010043e056020400e1e0080183a1c0103c020b6020083601000158081a0380802006
  | 6, 0, 1 => 0x1b08c0e02148058082703910860160800884010702d808100383c02416200fc0e020780587c3d038f01e0160209404011d8398081001064023a60201c70020001587210038e004376020d80e2900859808071a80468056198400e011905980807010a4022861881c04010002d80827010c0020e6
  | 6, 0, 2 => 0x2040220f008398a0100393c1e0160209c0e2d1480580e02078040a4e61c8400e471b8058083603888520160201c044d000158082703930040160201c960f0081580807250042c0560801c1e012482d89007078042c0b60201c8e0f008158080701118022861f0f4040100039808100383c8a166
  | 6, 0, 3 => 0x1c040f0083540801000581c0561c8406e010b03980810039681e016020940e022c805808580883c02576118400e5607805808270391004016020400e110780580810038081e556020400e020795187c3d0394c040160201c0401001498080701144020060209c88020083982007010043e0b6
  | 6, 0, 4 => 0x2188040f00839808100384402006020400e022a00184e07148042c0b6020400e531a80588061038081e01602040225b078058081d2c0441e01602040c00207805820071c008000b6039581e010282d8085f039788c0160201c9e0100015872100393c6e0160209c04012e83987c3d2e16c1e016
  | 6, 0, 5 => 0x20400e2d0080180e6a078040a696158081e01029a18081001108020e60209c0e38010a580807010a402636020d80e26010058082703808180160209c0e010b19d80010098081e01503998ca010282d820072383c020b61e8081e0107191808071103c02056020c40e020080180802148041c636
  | 6, 0, 6 => 0x20d8e602390058080701004007160201c1e01380158085f0390c52016039bc1e010282d8080701004006e61e81c04010019180802079141c056020d80e561480580e5e07804da0b6021b00e02148058d610038541e0161981c04011901580807010c00228602188040100039808480383c02166
  | 6, 0, 7 => 0x801c440f0082d8081003820027463c0400e7707805808100103c022a60001020070400540010038080c0150801c040f009d98081003804007560801c9e010002d8081003808021f6000100e020600540810038040049602040041b0080182001000581c0b6020400e43009d1808100380818016
  | 6, 0, 8 => 0x201c04012e8a186c07010a4020b6038081e014002d8081003928021660201cfe020001587c07078042c7e6021f404013e015808270393c5201602040260207805820130103c026860201c8802008a180810078042c7b60209c52010b039808100103c9a0e61c84004013d03987210039e404016
  | 6, 0, 9 => 0x201cbc01001b580887078042c0564301c040f0082d808104280802006020740e0207915808270388852016021b00e8401005846100103c020e6020400e83078059043d0103c020e6020400e0f00a05808070103002286200f40e02078058200707804e00b60201cac010001587210039586e016
  | 6, 0, 10 => 0x22380e02148058081003a341e0160201c52010b0a18083603808520164601c04010002d80836010a4020e61984004011903985e02078041c2e602040040f0c805808104583c021660209c4c02008398081d4516c1e01601004000e0282d820071b8042c896038081e014402d87210039bc6e016
  | 6, 0, 11 => 0x22141e010b01580886038081e0160801d260f0082d80892010a4020e60801c04014882d87c3d03804001660209c0e900100582087078042c0b62e16c1e010282d808104383c02496020940e011d859808360116c52016080ac280f009a191e02390040a0b60209c0e561480580827038c002166
  | 6, 0, 12 => 0x801c049a00a658d60735004000560201c04014c0158081003a5c1e0163c01c0401000158082703804ba1660201c04010022180e024b0040a0b602040c00f00859808070f03c020561380852010702d80807010a4029560209c0e4400859808073310c02056020d928021480580010038541e015
  | 6, 0, 13 => 0x2170b601000158082703808021760801cee0f0093982014078041c0b60d01c040f0082d80807079142c056020400e1507805842072183c020b60201d140f009498088f01274020560801c780f0082d8b00207804ae0b6020d80e0218005808100383c029c60209c0e9b010058582b0100400056
  | 6, 0, 14 => 0x20d80e02009758000403808021750380852011402d8f0270380852016020400e0f04005808100383c029f60201c040c148058083603910040160801c2a0f009a5808104f03c02166020400e9300801808023900474056020740602078058081049804000e60801c280f0082d85810098081e016
  | 6, 0, 15 => 0x4e0722008020b60209cb85b14805808270380802a460801c04a30082d80810038501e016510400e0f0085980807012840200602040280f00839800040800832015118400e0f0085994010038081e016
  | 7, 0, 0 => 0x2040040f0083850e040801c1e010b2adc0825038081e0102b8104e3d0383c021670209c0e02218a402e100383c02165502dc081003aa4040f00baa020070103c020b70229c2002078041ce042e01c040100015c72102e01c043700b8102002078041c3a70209d4c07010a402e04080086e0107295c00040d01c0401003000d610039a802006
  | 7, 0, 1 => 0x20740e260103c02e040801d260207805c0810038081e011d38102007010a4023a7020400e0f230042ce040801c1e010b0b9c08070103c020557381020ad038081e01702008b20f008380ae040803c02000b039c7c101e8081e0107381020ac0103c020e7020411e022d80400e000201c70020781587c040803c02160738103a10038441e017
  | 7, 0, 2 => 0x2040040f598041ce0410840040100039c081d5781c040f00b8b0d6100380802007020400e29008002ce070103c02055902dc08105601c040f00b81020072783c02007022c420070103c02e040801c040f008a1c0810038085201143ac008af038081e0171f01020072783c02e001604056020080180810038081e014cb810205c2d83c020b7
  | 7, 0, 3 => 0x100e021480450c0403a281e010b015c085f038081e0102b8105e100103c020e7020411e075c00802e04038081e013e015c08071a8081e0102badc0810038081e017020400e77078042ce04082d80e0207805c08100103c020e3438102002148041ca57020d82007078042ce04082d40e0207805c0810038081e015a38007c3d0103c020e6
  | 7, 0, 4 => 0x1601020072780400e000209c0e0218005808250801c04011db8104a0701004000570204176070100400e2c038081e010282dc0810038081e013438102007008002cba71b08c20070103c02e04138400eb901005c08100116c1e011d38102002008001c3a7020414c02078041ce041381c1e010b015c08211381ccc0200b810203d0392c1e017
  | 7, 0, 5 => 0x38081e010001416e04080f40e4f07805c081003b041e010b3adcf010038081e017020400e020080074e04082980e0207805c08c00801c040100381020075f83c02167080081e01072f816e3e1ea3c0e0207805c58040801c02000b381020730383c021670204158022d83c02e045e8400e0207805c08105e01c0401003810203d078042c0e7
  | 7, 0, 6 => 0x3581c040f0081416e040801c040f00b1dc0810038081e012938104e07130081e0170217c20073319402e00020940e02008ed808c60801c04010038e4081003ae404017020418a070103c02e3e080f40e0200801c08105601c04010038f808100380400167023100e02078040ae040801c0401000a1c081003809860100381184100380802007
  | 7, 0, 7 => 0x100e022883c02c040801d700f00859c081003b3804010038119a070103c0205700010205c2d80400c040801d980207805c080701004007c02b8100e350100400057020400e020780596e0413abc0e0207805cd6040801c02000b38102002008001ca57000400e022100416cca02040040f00839c08c9080081e010738100e0f008580ac87
  | 7, 0, 8 => 0x20d820071103c02e040801c9e0f68805c0836038081e2900bb4008100383c02167020400e0200800d0e04080081e010733dc0004038081e012933280810038081e017020400e3507804e8e04080081e013d039c081053008b60f00b8102002078041c697020400e790103c02e04461840e0207805c080715808020002b8007c3d0380802006
  | 7, 0, 9 => 0x20400e022180400e040801c040f00b55c3a100383c021605b810207d0383c02167020400ed40100400e040801c04a30082dc0810038081e0169b8b0202b0103c026870201c1e010b01416e10690081e010702dc08215d81c040f00b81020a60380802007020400e0207804d2e040801c280f009a1c000408008e4011d3010200707b4402167
  | 7, 0, 10 => 0x20081e37008380ae78020400e0200801c08100399804011d380008072783c020561f0847a070103c02e102e01c04010002dc0821038081e0114381020260103c020e70201c040f4e8040aed6020400e0f00859c081047808e4011d38103a100383c02757020400e0f00858dae0403808020019015c08101e81c02000b3800080f008581c056
  | 7, 0, 11 => 0x201c040f250040ae0403a28b60f00815d6e040801ca60200b810200733004001676c8100e02078040ae1003808020005b61c0810039dcb60f00b81020070135c02007651ac20073503c02e04082bc040f00839c0e660103c020505b810208f0380860017000400e380103c16c0403808e40100015c20024d03c020e05b8104e100391004017
  | 7, 0, 12 => 0x20740e6f078a402e040801c0401001a5c08de0801c040f00bb740810038080200702041b8070103c02e000209c0e440100580810039581e3700b8000810038441e01616010200707804e0e040836c0e0200801c088f0383c021602b8102002078041c897358400e6a07804d2eca020400e0200801db2040801cac0f00b81020da038081e017
  | 7, 0, 13 => 0x20744a070103c02e040801c040f00b95c4e100383c021605b8f8083d0103c020e7022300e02078dc02e040801dc80200801dc604038081e0102b810040f148041c0572f8400e020780416ee2020400e0207805c20070103c027c05b810200207b84020e71f38020070103c02e04081f40e0100059c08df1381c040f00b8102007008002c057
  | 7, 0, 14 => 0x201c040f0081564e040801c4c0200801c3a070103c520105bb647210038086e0177481020070103c02e040801c1e3000859c200701004000b5738102002078041c637020d8e6070103c02e04080081e01073a1c08272e01c042900bb6420e7038081e017000100e01000580ac001c8400e3700859808e60801c0401003810040f008380ab27
  | 7, 0, 15 => 0x760400e020780416eeb020400e0207805cf010038081eea00b81c040f008580a0b70208592070103c02e2c020081e0107015c0810038081e0131b8102007078042c647020415e070100400e041b0f40e0207805c72100383c021605bb1020070103c020b70201c0437008000ae000209c0e020097580827039984c0200b81020072b03c52017
  | 7, 1, 0 => 0x2040040f008ec1cee31c8400e021b805c08ef0801c040f00b8000862038081e016020081e01000380ae040801c02000b2a9d50040801c04010038f80802078041c0570801c0401001f016e04138400e380103dc081d2c0081ee100b8102007078042cee7022300e02078a402e04038081e015d015c0810038081e0176b81020070a0081e017
  | 7, 1, 1 => 0x358400ef00103c02e0403808020002ac9de6040801c1e010b38e40810038e0040f71f01020072b03c02e0403808520100015c08104781c880200b81020070100400f2735810040f008380ae040801c040100091de204038081e0102b8007a070103c02646020744a070100400e2c280400e0207805c081003a40040f00b810208f03bc004017
  | 7, 1, 2 => 0x1f01118070103c02e040801c1e010b15dc00040821c040f00b00008100383c024960217c20072183c02e040e8f40e6f07805c081003bd4040f00b80008100380884016020840e260103c02e041b0400e5607805c0010078042c0e05b01020073783c6e017021b020070103c02e041b01c040f00815c0810039581e01003811e8070103c02b27
  | 7, 1, 3 => 0x217c4e07010a402ed90801c040f0082dc081d038081e013f38b00807010040005700010c4070100400c2c1c8400e021b805c08f80801c040f00b8f8081003998ca0170001020077b80802c041e8081e0107015c58107381c040f00b81118070103c02007023d820070103c02e070103c020e0282dc2002078dc020e05b80020072783c020b6
  | 7, 1, 4 => 0xe8f40e020780416e0403809f80f00815c08270801c04013a38f808070100400057020400e380103c16efb020400e0200801c0810690081e01073811be1003808020070201df402078040aef9020400e0207805d60040801c1e010b38102002008001cbe7020411e0701004bae04081cc0e5607805d60040801c9e0f00b81020077803c02167
  | 7, 1, 5 => 0x23104e070103c02f00020400e0207805c2002078a4020e05b8111e02079c802057358100e02008000ae040e81cde0f00815cd6390801c043700bbfc0810038081e017020400e02008017ce040394c040f00815c0810038081e017f381020077e8081e017020400e44078042ce0412840040f00839c0004038081e4502b14008100383c02167
  | 7, 1, 6 => 0x20400e0f009742ce1d038081e010282dc087d038081e0102b81020e70383c021670217c2002078041ce04080d4040f00839c08100380802008138400e0207c04020b7000400e010005816c070116c1e010282dc088c1e81c040f00b8100e66010040ab27020400e0200801b0e230e8400e0207805c08075c0081e0102bb8c20070103c020b7
  | 7, 1, 7 => 0x2074040f148041ce00020400e35008d1808270801c9e0f00b8400e028203c020b7038081e650081416e040801d140f00859c09030801c040f00b810be10038081e017080081e010702c5ce000201cfe0207815858100103c020e05b8100e02078040a6d71f01020073783c02e040801cac0f00815c72040801c6e010b38104e10078042c0e7
  | 7, 1, 8 => 0x201ccc02008000ae04080081e0119039c08c4080081e0107381020a6038b41e017000100e56078040ac044601c040f00815c721003ae0043700b8102087078042cba7108400e0f0085816e2c0801c040f0082dc200207804000e05b810d8100394c040171f040040f0083816f050201c040f00815c0821038081e011db8104e10038a402167
  | 7, 1, 9 => 0x231020070103c02e040801d360207805c088f039581e0102b8000827038a4021660241c20070103c02e040e81c040f00ac9c46270801c040f00b840ee02078041c0b735840040f0083816e040801ccc6500815c081d038081e2900b8000810038081e4d6000e4200701004f4c047a0081e0107015c66040801c02000b38102002078041d067
  | 7, 1, 10 => 0x2074045b078a402e27038081e010282dc08104781c04013a3b5a1810038081e017020421607078042ce000201ccc65008159c70a0801c040f00b8102007078042cc870209c0e020780612e6b0801c040f0082dc087d03808020002b810be10038088c0178401020070100400e360801c040f0082dc08270801c02165d3810203501004000e7
  | 7, 1, 11 => 0x178400e0f0085816e3e0801c04010002dc090f0801c040f00b8103a07010a402007020411e071b8042ce040801c9e0f0082ddc6041381c042900b8104e02078a4020e7020400401000c81ce10038080200058b9db2040801c043700b8121c10038081e0177101020075c80802e10038081f0d0082dc081d038081e4600b810200f008581c0b7
  | 7, 1, 12 => 0x400e02078049cc390801c043700859c3a10039bc1e0105b8100e024b03c020576c8102002078041ce100394c040f0082dc08100103e20010738104e10038881e0170209420073300802e10330081e010702dc72040801c02000b38100eb90103c02057020400e5e07804dae041b0740e0214805c0821039781e4600b8104e100380966017
  | 7, 1, 13 => 0x20411e07148042ce000201cde0f00815808070103c020589381020074516c1e01702074e6070103c02e040801ca60200a45db2040801c040f00b8100e020780468057020747a02078041cef3020081e0107015c0004039781e0136b4440810038081e017020940e020780450e04760400e0200801c083d038081e012bb8100e02008002c057
  | 7, 1, 14 => 0x38081e0102c5416ee3020400e0207805c2007078042c0b67bb5820070103c020b70801c1e010b02cd2e04084500e0200801c0010039fc040f05b0400e0207804da0b70201c040f0081626e000103c020e0282d8d70a0801c040f00bb8c08100103c020e7020747a070103c02e041089c0e0f00859c58041381c042900b8004610038081e016
  | 7, 1, 15 => 0x4781c040f0081416ed9020400e1e07805c090a0801c1e010b38103a3d0116c1e017020400e0100058e8ed9020400e0200801c080701004003402b8100e0235004000570801ccc020080016e000801cac0f0082d8081d0103c020e02b9ac082703808520170201c0401000380ae390801c043700839c08361381c042900b9e020070103c6e017
  | 7, 2, 0 => 0x3c0400e02078a402e000801ccc650082d80010039dc1e016c301020028b83c020e7020400e7707804d2e040e8f40e0200801c08100380a2c0100380118070103c020b6798100e02008000ae04139cc0e0207805c0807220081e0102bb645810158081e0170209c7a02078041ce040e81c040f00815c08104781c02000b381020ac0391c1e017
  | 7, 2, 1 => 0x209c0e66010a402e000209c0e2601005808103b8081e010738100e022d804000571c8400e022d8dc02ed6020840e5e07805c08105d81c1e010b38106c100103c020e70001c04010001416c041081cbc0f009b5c6604038081e0102b8100e02078040b1a71f3b07a070103c02e040823c0e0259805c08100383c02168cb810040f0083a30057
  | 7, 2, 2 => 0x1f0407a07078042ce1003ae4040f0082dc08105601c1e010b38103a0701004000570209c20073f8081ee0403a50040f00815c20070128c1e0105b8102007078042c287000400e6a07804d2c001781c040f008b98d610038081e0134381020e7039581e017020d820070103c02e04138081e0107015c0810038081e018db800202b0103c02686
  | 7, 2, 3 => 0x106c07010a402c04138400e5607805cf010038081e010038100e02078040b2070247c20070103c02e3e3c0400e0207805c091e038081e0102b8100e0232804000570801c040f0082e3ae040801c040f00c71c0827038081e0102b80066100380802326020411c070103c02ed9020411e0239005c08072c83c021602b8f80810038f01e017
  | 7, 2, 4 => 0x10200707804e0c041b040045b07805c5810038081e0134b81020070103c024e7020d83a580103c02e040d01c040f00801c08100393c1e0134392020070103c020b7020400e02008005ce040801cde0f0095dc20070103c023405b81020070103c03227020842007008002ce040e960040f00801e42040801c040f00b8f8081001004000e7
  | 7, 2, 5 => 0x20400e02078064ce10038081e012b82dc08270801ccc6500b8100e020097400057020414c07078042ce040801c052507805c081003c9004010038111827038081e017020bc2007078042ce048f01c040f00a21c00100380a460f00b0b00810038501e01702040b85b078dc02e040801df40207805c081003809820f00b8102007078042c687
  | 7, 2, 6 => 0x224820070103c02e0408170b60f14805c08103981c040100381020070103c02a4702040040f00838dae041381c042900859c3a100103c020e05b810207d0103c020e70204250070103c02e39022300e0207805c0802078041c0505b81124100103c020e70209c0e02008000ae39138400e021b805c20070103c020b93b9e020070103c024e7
  | 7, 2, 7 => 0x223c040f008380ae100103c020e8c02dc7c040823c047200b8106c104a0081e01702041a40207804d0e040801c1e013d059c08103300802000738102007078042c6979501020070103c02e040801c040f009b5c08271e81ccc0200b8400e440103c020b7020400e560780416e049481c040f00815c08c90801c1e010b38411e0701268020b7
  | 7, 2, 8 => 0x10207d01004f8c003c01c040f008158080701004000505b89c2002078041c0b702040b85b0780400e000201c040f00a21808270380852010738f808102e16c1e0170e840045b0780416e040801c040f00a55c20d20383c021605b810200733008020070201c040f009d00ae044601c040f0082dc08361081c040f00b84256070103c020b7
  | 7, 2, 9 => 0x2041e80207804aee04980400e0207805c088f0116c1e0102bb2808100380966017020400e6a07804d2e04080081e72008e9dac040801c04010038102002078041d2f7020400f2e0103c02e04080ac040f009a1c08100103c60010738125a10038081e017000100401000380ad2c020400e0207805c20074a0081e0105b8104e073300802057
  | 7, 2, 10 => 0x798102002078041ce1d1081c040f0082dc082703910042900b8103a270380852017022300e0207cc802e040801c040f00bb9c081d03a28040f00b800088c03808020060201c1e010b01564e041e81c040f008a1c082703808b62900b8023c070103c020b61c8411e07010dc02e001381c04290082d808270801c6a0200b8126210038081e017
  | 7, 2, 11 => 0x6b0f87a070103c02e04083c0040f00839c081d8581c040f00b8103a070103c02c87020400e0200800c8e040801c1e011d859c0810038081e0189b800088f011c802056020400e020780668e04038081e011d015c0010690081e01573010207d03998040170212020070103c02e3e1e81ccc0207805c0004084cc04010030100e0f0085974057
  | 7, 2, 12 => 0x24e420070103c02e211381c040f0082dc08104781c049a00b81020070103c0338735841a4070103c02e040801c040f00cddc09360801c040f00b8400e5801004000b7020408802078041ce00020410e0f008598a004080081e010738104e074a008520170223c0e66010040ae040801c5a0f14805c0810038081e0193b8102135038081e017
  | 7, 2, 13 => 0x204278070100400e040801c7002078ddc2007078a4021605bcec08100103c020e7020751e07010a402e04128400e0f00859c08100103c025d07381020d20383c021670204256070103c02e1003ce8040f0082dc001d2c0081e0105b0107a07078042c0570201c04010001450e100383c6e010b02dc2007078042d0905b8102007220081e017
  | 7, 2, 14 => 0x20744e580103c02e10038081e011402dcf0270801c040f00b81020071c0081e297020400f3f0103c02e041089c0e4307805c58100383c021605b80008075c80802056082f00e020780416e049f0400e0207805c58100393c1e0105b810be100383c021670208420072f00400e040801c1e010b19dc0004138085201073010213d038081e017
  | 7, 2, 15 => 0x836c0e020780416e10038081e0105b2dcf010038081e0105b81042270103c020e70801c04430780416e040801c700207801c20a6038081e0105b8400e0207804166871609c202b0103c02e040801d260f008e9c00102e16c1e0105b0400e77078042c0b7358400e0f0085816e100103c020e059a1cd6270801cd40f00b8400e0f008002c0b7
  | 7, 3, 0 => 0x9410801c040f00b8b020073b8081e0170204280070103c02e040801c9e0f14805c20073b96c1e0105b80020070128c020b60001020070a03c02ce3020400e0f00859c0810078a402160738104e07010a4022870209c205c2d83c02e0485040040f00839c081003ce8040f00b8400e020780416697
  | 8, 0, 0 => 0x1020070103c0228700000081047808e4016023b0203d038081e018000114e10038081e0176c8b00810038081e0180001020070103c023a7000118010038081e0170000008100394c0401602084208f038081e018000b008100383c021670001020bc038081e01702310203d038081e018000b008100393c1e0170001020bb038081e017000102007078042cba70217c2007330081e018
  | 8, 0, 1 => 0x7c3d038081e016000104210038080200700010208f03998040170000008102e16c1e016001ac08100383c02167650e40810038081e018000102002078041ca570207420070103dc2018020411e070103c023a8000100e022c83c020570001020070780400167000f8203d038081e0171601020070103c6e0180001020ac038081e017000f808100383c0216702041788f038081e018
  | 8, 0, 2 => 0x1020073303c02167000400e020780416d873581020070103c52018000100e02079c802057001e00810038081e01700040b8070103c020b700010203d0383c02167020400e02079c8020580001020a6038081e0171601020070103c52018718f80810038081e018000105e10038081e0170001020070103c02a570001020070103c026873581020070103c6e018000100e2b0103c02057
  | 8, 0, 3 => 0x41a4070103c020b71f01020070103c02008161ac0810038081e018000b00810158081e0170001020070103c02cf7023184210038081e0180001020070103c027a70001020070103c026971601020070103c02008003740810038081e0171f0b00810038081e018020400e660103c6e0180001020db038081e017003280810038081e017000119210038081e017001ac0810039a81e017
  | 8, 0, 4 => 0x400e2b0103c020b7000102007078042caa7020400e02078040ab28002a00810038081e0170001020070103c028970209c205c038081e0180001020af038081e017000400e024d03c020b7000100e02078dc02057020400e660103c52018000102007130081e017000400e020780416ae73581020070103c0200800000081003ae4040161f1ac0810038081e018000000807078042c056
  | 8, 0, 5 => 0x1020073303cca017000b008070103c02057020400e02078a402168000400e02079c8020b7020400e020780400058358102007330081e0181601020070103da2018020400e660103c02008000100e02078040ab271f0102007330081e018000f8083d038081e017000100e02078a4020571c810205c038081e0180001020070103dc2017020400e02078dc02168160102007330081e018
  | 8, 0, 6 => 0x20400e02078a4020e8020400e0207804001681f01020070103c02168000002007078042c0b60209c2007158081e0180217c4e10038081e018001ac08070103c02057020407a07330081e0186b1ac0810038081e018020400e020780416d880001020070103c023b7000100e020780400057000f808070103c02057020400e02078dc020e800011be10038081e01702040b8070103c020b8
  | 8, 0, 7 => 0x20400e022d83c52018020400e0207804000e81f01020070103c020e8000400e02078a4020b7000000810038e0040f6000104a10038081e01700010205c03808020070207420070103c6e0180001020d2038081e0170209c20070103ce4018020400e020780416ae8000103a100383c02167020400e660103c02058020400e022d83c6e018000107a070103c02057000400e02078dc020b7
  | 8, 0, 8 => 0x1020070103c02327000118810038081e0171f01020070116c1e018000400e0207804000b7000f820070103c020b7000103a070103c520170209c20070103c6e018000400e0207804162e7000b020070103c020b7000104e100383c02167020400e440103c5201800010be10038081e0170207420070103c520180001020071a8081e017020400e020780400348004200810038081e017
  | 8, 0, 9 => 0x358103a10038081e0180209c20070103c520181f01020070103cca018020d83a10038081e0180207420070103c0200800010200701004007c70001020071a808020071f0103a10038081e018718104e10038081e018000100e02078042c057000400e770103c020b7001ac20070103c020b76c8e40810038081e01800011e8070103c02057020400e022d83c02008160103a10038081e018
  | 8, 0, 10 => 0x20400e66780081e0181f0104e10038081e018003640810038081e0170001020070103e20017000100e023503c02057000400e660103c020b702074203d038081e018000102007011c802007000100e02078041c057160104e10038081e018000102002078dc020e70000008100393c1e016000104e070103c520170001020070100400327000000810078042c0e6000102007078042c0b7
  | 8, 0, 11 => 0x103a070103c02057020400e02078040b428020400e020799402058000100e022d83c02057000000e02078040a0b60207420070103c020580038c0810038081e017000102002078a4020e71f0e40810038081e018358104e10038081e018000103a3d038081e0176c810208f038081e018020d84e10038081e018003cc08070103c020570209c20070103c020080001020070103c03097
  | 8, 0, 12 => 0x400e02078041c0b7000104e070103c020570001020073b8081e0171f010208f038081e018000106c10038081e0171c8102007330081e018001ac08100103c020e73581020070103c020b800010200207804000e7000f808100103c020e70209c2007330081e018000104e3d038081e017000100e020799402057000400e02078042c0b7000b008100103c020e71601020070103c020b8
  | 8, 0, 13 => 0x802078041c0560007420070103c020b700010207d038081e017000100e02078040a0b7020411e07330081e018000400e022d83c020b7020400e660103c027480208420070103c8c01800010208f0103ce4017000103a10039bc1e017000102007298081e0170209c20070103c021680001020660103c020e7020400e660103c020b8000f808100380802007000400e023503c020b7
  | 8, 0, 14 => 0x1020070103c02aa700000081003998ca016000100e022f03c020571601020070103c02688000111e070103c02057020400e02078042c0b80001020073300802007000000810039581e0160209c2007011a81e0183581020bb038081e0180209c20070103c020e8000100e02078040b157020414c070103c52018000400e0207994020b7000000810039fc040f60001020070103c026d7
  | 8, 0, 15 => 0x207420070103c020b8000002002078041c0b6020400e022d83c020b80209c20074a0081e018003cc0810038081e0173581020070103c026986b0104210038081e0180209c20070103cca0180001020075c8081e017020400e02078041c0b8020744e10038081e0180001020070103c6001700000080701004000560209c20070116c1e018020842007330081e0180009c20070103c020b7
  | 8, 1, 0 => 0x1c81020072c0081e018000104e100103c020e70001020070103c025d70209c20070103c020b8000103a100116c1e0170001020070103c0318702040b8070103c52018000102002078041d18702074208f038081e018541ac0810038081e018000102007220081e017001400810038081e01702040b8070103c6e018000102007780081e017540b00810038081e018000103a100103c020e7
  | 8, 1, 1 => 0x209c20070110c1e018000b0d610038081e017000102007078a402167000005810158081e016000121410038081e01700000d610039a81e01600000f010038081e0160209c20070103c02288000104227038081e0170209e1410038081e018000102002078041c0b702040b8070103c020080000008270380852016020411ee7038081e018
  | 9, 0, 0 => 0x400e020780416c040801c046a07805c0810038081e0107381020070103c02167000100e02078040ac6b020400e0207805c0810038081e010038f80810038081e0171601020070103c02e040801c040f14805c0810038081e3700b80008100383c02166020400e02079c802e040801c560207805c08102e01c040f00b8104210038081e017
  | 9, 0, 1 => 0x4080081e0107301020070103c020b70209c20070103c02e040801c040f32805c081d0801c040f00b81020070116c1e017
  | 10, 0, 0 => 0x810038081e016
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xff8fe003f20fe00ce7e6100e3b1c67000bfefc000fffffffffffc0000000ff841efff2001ffb78bfe029f893e0a50958e2920926731819efce3b1c67
  | 0, 1 => 0xce7e61031c4e39800701ffc0df01ff000bfefffff0000ce759fff1c41c6700000003fffffffce759ffc0001c67318be000e3bff98860a60fe7c38f87
  | 0, 2 => 0x318a6000e3be398487401fd6076c1fb78bfe016076c1fb78bfe029ff93ffff8fe0000df01ffce741fff1c40067b78bfefe9f893fffff40103fff0000
  | 0, 3 => 0x31819efc0001c67b78bfe029e09380ffffe103ffffe00ff840003f20fe00b78be002920fe00fff58103fff1c00ce0e7eff11be267fff40100000ffff
  | 0, 4 => 0xfffe6103fffe398fff401039fc0000fff59ffffff1c6731818000e3b1c00ffffe1000000000b78be0029f89380ffffff03fff93e0b78000fe9f86c1f
  | 0, 5 => 0xfff40103fffffff00000003fff0000b78be0029e09200fffffffff20fe00ff8fe000000000000001efc0d801ffce7401031c4000000019efc0001c67
  | 0, 6 => 0xce7e61000000000ffffe103fffff98b78bfefeffb9fe731819e008381060fffffffce3b1c6731819efc0000000fff40103ffffe00ce7401000000000
  | 0, 7 => 0xfff401029200000fffffffffff0000fff401000000000b78bfe029f8920031800000e3b000000001efc01b0067ffffffff1c4e398b78bf8e29209267
  | 0, 8 => 0xb78be0029209200ce7e61031c48380a50bfefe9209267ffffff039fc93e0b78a60029f88380ce7e6103fffe398487401016006c00fffffffffff9200
  | 0, 9 => 0xb78bfe029209200000000016df6dffb589defe9209267fffe61039fc8380b78be0029209200ce7e6100000e398487401016046c18fff40103fffe398
  | 0, 10 => 0x1efc00001ffb78be0029e09380a5095efe92092674a7621016df6d98ffffe1039e4f39800001efc0006dffb78bfefe920ffffffffffff1c40000
  | 0, 11 => 0xffffff03ffff3f8b78000029f80000318bfefce3bffffff8ffe03ff8ffe0b78be0029209200b78bfe029f893ffce7fffff1c4ffffff840003f200000
  | 0, 12 => 0x487401010040000ffffff039fcf3f8860a60021c0838000000000000ffff007001000df0198fff40100e3b0000ffffe1000000000ffffe103f27fe18
  | 0, 13 => 0xb78be0029f89200318bfefce20ffff000000fc0006c1fffffe103ffff398fffffffe9f893e0b78bfe000000000000000016076c1f000000000df01ff
  | 0, 14 => 0xb78bfe03fffffff00000003fffff98487401016076c00000000fc6030c07fff40103fe40000ce0e6003100e200000bfeff1c4ffff487401fd6006c00
  | 0, 15 => 0xb78bfee29209267000bfefffffffffff8ffefff3bfe6731818000e201c0000001efc0db01e731819efffffffffffffe1029209200fffffffe9209200
  | 1, 0 => 0xffffe103f24fe18fff40103fffff98ffffe103f27fe00fff401039e40000b78bfefe9f893e7fffffffc0df0000487401fd6076c00000bfefc00001ff
  | 1, 1 => 0xffffe103fe4ff98ff8ffefff20fe67b78bfefe9fb93ffffffe103fff9200ffffe103f20fe00b78bfefe9f8ffff00000000e3b1c6700019efc0007c7f
  | 1, 2 => 0xb78bfefe9ff93ffce7fe1031c4ff9800001efc0000067ff8e6003f20e200b78bfefe9fb93e7fff40103fff019800001efc61b0c67ffffff029f893e0
  | 1, 3 => 0x487401016076c18ffffe103f24fe00ce0fe003100fe00487401016046c00ffffe1039e49200ce7e6103fffffff00000003fe4ff9831801efce3b0067
  | 1, 4 => 0xffffe1000000000ffffe103fe4fe00007001000c40198000000fc6036c1fce7e6103fe4ff98fffffffd0040000860bfefe1c0fffffffffffc0000067
  | 1, 5 => 0xfff40103f20000000000003f20fe00ffffe103fe4ff80ffffe103f20fe00487401000000000487401fc0000000ffffe1039fcf200ffffffffff8ffe0
  | 1, 6 => 0xffffffff9e4f398ffffff03f20fe00ff8fe0fff20fe1f00019efc01b1c67ce7e61021c08380000a6000000e398ffffff03ff8ffe0ffffffffffffe00
  | 1, 7 => 0xce7e61ff1c4e398007001000df0000fffe6103fffe200ffffff03ffcfff8fff401029f80000487401010046018fffe61039fce398ffffff029f893e0
  | 1, 8 => 0x1efc01b01ffffffff03fffffe0ff8fe003f20ff98ffffff029f893e0b78bfe029f80000fff59f03fff1060ce7e61037c7e398ffffe103fff0000
  | 1, 9 => 0x31c4e398ff8fe003f200000fffe61031c4e398b78bfe029f8f3f800000003fffe398ffffffff9fcf3f8fffe6103fff0000000bfefc0000000
  | 1, 10 => 0xb7819e029f81060fffffffffff93e000001efc0df01ffb7800002ffb0000000be000000ff98ff8fe003fffffffce7e6103100e200fffffffd0046018
  | 1, 11 => 0xffffff03fff0000fff401fffff0c07fffffffff200000ffffe103fe4fe00fffe6103fe4e398ff8fe003f27fe1ffffffffffe4ff98000000029f893e0
  | 1, 12 => 0xffffe1000000000fffe6103fffe200000000000001c67ff8fe000e201c00fffffffffffe398ffffffff9fce398ce7e61031c4e200ffffffff100e200
  | 1, 13 => 0xffffe1029f89200487401016076018000000006030c07ffffe103f20fe00ffffffffffcfff8ce7e61021008200ffffffffffff3f8007001000000000
  | 1, 14 => 0xb7819efeffb1c67ffffe103fffe398ffffff039f8f3e0ff8ffefff20fffffffffffc000ffff31819efce3b0000fffffffc000fe00ffffff000000000
  | 1, 15 => 0xfffffffffffe200000000fc0030007ffffff039fc93e0ce7fffff1c4e398fffffffce3b0000b78bfefe9f893e0fffffffc01b0067fffe61029f88380
  | 2, 0 => 0xfff41ffffff0067007001000c40000fffffffc00093e0ce7e61039fcf3f8fff40103fff6c1f318000008380000ce0e6003f20fe00fffffffc6030c07
  | 2, 1 => 0xffffe103ff8fe00fffe6103fff8380860a60029f893e0ffffff000000000fff401031c40000fffe61000000000487401016070000fffffffe9f80000
  | 2, 2 => 0xce7e7fff1c4e398b78bfe008381060000bfe0000093e0ff8fe003f3bfe00000bfefc000fe00000a6000000e200fffffffc0001c67ce7e61031c40000
  | 2, 3 => 0xffffe103f20fe00fffe6103fff838000000003ffffe0000019efc6031c6700000000007001f000bfefc00093e0487401fd004601800701ffc0000000
  | 2, 4 => 0x39fcf3f8000000fd6076c1fce7e61031dfe3ffb78bfe02ffb93e0b78be003fffffff31819efc8381060fffffffffffff98000bfe00000f3f8
  | 2, 5 => 0x701ffc0c40198ffffff039fcf3e0ffffff029f893e0fffffffffe4fe00ff8fe003fe4ff98ffffffff9fc93e0ff8ffefff20fe00ffffff029f893e0
  | 2, 6 => 0xfc0000c07ffffff03ffffff8ff8ffefff20fe0031819e00e3b1060b78be002f209e00ce7e61031c48200ffffff03fff93e0ffffff03f209200
  | 2, 7 => 0xb78bfefe9f89fe7fffe6103f20e200ffffff03ffcffe0ff840003f3b0000fffffffc0c40198b78bfe03fff93e0ffffe103ffffe000000000000001ff
  | 2, 8 => 0xbe000000fe00ffffff03fffe398ffffe103f20fe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80f804be00fc02c66e6b24aa95556000feb6c000ffbbfffffffc4924910f8006b27e0003b907c07e001f803e0e52958e3b6db6ef399194d8e3b1c46
  | 0, 1 => 0xc66e6b271c4e3b907f07fb41ff03fd000feb6fb6d4954c661804b1c41c0200000003b6db6efc66180480801c02399ffffce3bffff3e51ead8fc31fa6
  | 0, 2 => 0x399e7fb4e3be3fdf83f81ffe07fc1f07c07e03a95b50f07c07e001fd03edf80f804856d4aedc66000031c4000007c07f241f803f9fff01493fff0044
  | 0, 3 => 0x399194d84121c0207c07e001d003a0ffff94dbffffc46f8000003e00b402000f8048000fc02fff194dbfff1c46c19e149303be044fff01490492b6ab
  | 0, 4 => 0xfffe7fb7fffe3fdc7e014031fc0040fff194dbfff1c46399194d8e3b1c46fffffffc492491007c07e001f803e0fff07e93fff03e407cf956c1f8fc5b
  | 0, 5 => 0xfff01493fffb6ef00000003b6d0044064000001c00000ffffffffe92fd12f80f8048400480007c07f241f803f9c66000031c40000000180480001c02
  | 0, 6 => 0xc66e6b240804110fffffffffffffff3fd1fed8ffb1fe6018014000380040fffffffcebb5d56399194d84120800fff01493fffb446c66000000800000
  | 0, 7 => 0xfff014904920000fffffffffff4954fff01490492000007c07e001f8014039901490e3b00440190149003b0044ffffffff5d6ebb9e52958e3b6db6ef
  | 0, 8 => 0x6406a000800100c6606a031c403a0e52ffbefb6dffffc7e07e031fc03e007c07e001f803e0c66e6b27bede3fdf83f80dbe02fc02fffffffffff4954
  | 0, 9 => 0x7c07e00090010000000003b6db6effdb9dcfbf7fbeefc7e07e031fc03e007c014000900000c66e6b24080e3b9f82f816fe04fc1bfff01493fffa2ed
  | 0, 10 => 0x6b2400003b906406a001c003a0e52958e3b6db6ef024623040804110c66e6b271c4e3b9000feb6c000ffbb000feb6c000ffbbffffffff5d64910
  | 0, 11 => 0xfffe7fb7fffe3fd07c014001f80040399ffffce3bffffffcffe4bff8ffe200000000000000007c07e001f803e9c66feb6f1c4ffbbf8000003e000000
  | 0, 12 => 0xc02000030040000c7ee7f271fce3f906406a001c003a000000000000b6ab07f07fb41ff03fdfff01490ebb0044fff014904920000f83f81ffe07fc1f
  | 0, 13 => 0x7c014001f80040380feb6ce00ffbb000f816c000fc1bfffe7fb7fffe3fdfffffffc5fa4bf007c07e00090010000000003a05b40f0000000016d02ed
  | 0, 14 => 0x7c07e03bfdb7ef00000003b6db6eff83f80dbe07fc06381180d8e031c06fe600003fc40000c00e0003000e000000feb6f144ffbbf83f81ffe02fc12
  | 0, 15 => 0xe7e97ee3bfdb7ef000feb6fb6dfffff99f94dbe3bfc4638018048e001c0207d07e901fb03e4399194dbf7fbeefc66e6b240804110fffffffc4924910
  | 1, 0 => 0xf82f816fe04fc1bfff01493fffb6eff83f80dbe07fc06c66000031c4000007c07e001f803e0fffffffc5ff4954f83f81ffe07fc16000feb6c0004bb9
  | 1, 1 => 0xfe6feb6ffc4ffbbf80f804be00fc0207d07fb41fb03fdfff01493fff0044f83f80dbe02fc0207cfff6c1f8fffb00000000a291446000f816c000fc1b
  | 1, 2 => 0x7d07e901ff03edc66feb6f1c4ffbb000000000000000f80e0003e00e00007d07e901fb03e4fff07fb7fff03fd399194d8e3b1c46c7e07e001f803e0
  | 1, 3 => 0xf83f81ffe07fc1ff82f804be04fc02c00f804b000fc02f82f804be04fc02c66000031c40000c66e6b27bedf7ff00000003b44b6ab39901490e3b0044
  | 1, 4 => 0xffff94d84924800fe6f804bfc4fc0206606b241c403b9381f81fce03fc1fc66e6b27bc4f7bbffffffff4964910064feb6c1c0ffbbfffffffc4924910
  | 1, 5 => 0xfff01493e92000000000003a00b402fe6fea4bfc4ffa2fe6feb6fe80fd12c02e01240004010f83f81fc4024810c7ee14031fce040ffffffffffafff2
  | 1, 6 => 0xffffffff5d6ebb9ffefff6fe90fd12f80f816fe00fc1b019194d803b1c46c66e6b241c043b0000e6b24000e3b9fffffedbffaffe2ffffffffffffd56
  | 1, 7 => 0xfe7febff5c6ebb907f014901ff0044fffe7fb7fffe154ffefff6fffcfffbfff014905fa0040c02e0127004e019c7ee7f271fce3f9c7ee7f241f843f0
  | 1, 8 => 0x1907fb403b03fdfffffedbfffffe6f80feb6fe00ffbbfff07e905fa03e007c07e001f80140fff01493fff0044fe7e6bb7fc7e3bdffff94dbfff4844
  | 1, 9 => 0x3144a2a9f80f804be004800fffe7fb75d6e3b907ce7f241f8e3f900000003b6da2edffffffff5feebf9fffe7fb7fff4154000feb6c0004910
  | 1, 10 => 0x7c014001f80040fffffffffff4bf400006b2416d03fd3fd01490ffb0044000feb6c000ffbbf80f804bf6dfeefc66e6b27080e110ffffffff496e919
  | 1, 11 => 0xfff07e93fff0144fff194dbfff1c46ffffffffe924910fe6feb6ffc4fd12fe6e6b27fc4e3b9f80f804be05fc0ffffffffffd6ffbb0000000016802e0
  | 1, 12 => 0xfe6feb6c4804910fffe1493fffe044000000000001402f80f8048e005c02fffffffffffebfdffffffff5feebf9c66e00031c4e000ffffffff492e910
  | 1, 13 => 0xffff94d85fa4840f83e01b7e07e01d00000000a011406ffff94dbe92fc02ffffffffffefffbc66e6b240804110fffffffffffebfd06606b240800110
  | 1, 14 => 0x3fd194d8ffb1c46fffffffffffebfdc7ee7f271f8e3f0f80feb6fe00ffbbfffffffc492ffbb399194d8e3b0844fffffffc492fd12c7ee7f240904110
  | 1, 15 => 0xfffffffffffe954001000900030004c7ee7f271fc43f0c66feb6f1c4ebb9fffffffcebb495407cfff6c1f84bf0fffffffc4bb4954fffe7fb45fa43f0
  | 2, 0 => 0xfff01493fff0044066000001c40000fffffffc4924bb0c66e6b271ece3f9fff01493fffb44f018014000380040c00e0003a00f402fffffffce935d16
  | 2, 1 => 0xffff94dbffafc42fffe7fb7fff43f406406a001e803e0fff07e904920100fff014935d60000fffe7fb44924110f8300093e070004fffffffc5fa4950
  | 2, 2 => 0xc7fe7fb71d6e3b907c07e000b8014000006a0000003a0f99f94dbe3bfc46000feb6c000fd12000e0000000e000fffffffc4925d12c66e6b271c44110
  | 2, 3 => 0xffffffffe92fd12fff07e93fff03e400000003b6db446381180d8e031c0600000000005000d000feb6c0004bb0f83f81ff406e81907f07fb40920110
  | 2, 4 => 0x316ca2e9381180dbe07bc0fc66e6b271ede3fd3fd07e90ffb03e400000003b6db6ef399194d843a0840fffffffffffffff000e6b24000e3b9
  | 2, 5 => 0x7f07fb41d603b9c7ee7e031fce3e0fffe7fb45fa43f0fffffffffd6fd12f80f804bf44feabffffffff5fe4bf0f80feb6fe00fd12ffefff6c5f84bf0
  | 2, 6 => 0x180480001c02ffffffffffffffff99f94dbe12fc0239901490e3b004438018048e001c02c66000031c40000fffe7fb7fff43f4fff07e93e920100
  | 2, 7 => 0x7c1fe481f81fe2fffe7fb7e92e110ffeffe4bffcffe2f9901493e3b0044fffffffc5d64bb907c07e03bfd03e4ffffffffffffd560000000000002a9
  | 2, 8 => 0xf8048000fc02fffe7fb7fffe3fdfe6f804be80fc02
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 60 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 60 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 323 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 323 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 323 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 323 then wireAt i else 0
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
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 1000003 zs)
def CN : Nat → Nat
  | 5 => 28
  | 6 => 539
  | 7 => 2203
  | 8 => 596
  | 9 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe3e8b453e3b205e3cd419aeecc4155cfc22ab836ba66b860b9dfc093b9142c06b84f6250b487daaaad2a5dd1a12246a892e0a8028b6e899087a5c6bd864c3e867993ec2177411aa85bb9e97851d64f6e4e5ffa533b08a5173aefe65139f36b6d2c48d1f82900663b24bb809212c252c1
  | 6, 0 => 0x14f07c8214ed589a14a8fff314a2101b1436997d131d50c912ed4e1f12e5bd5c12631973125568d2118c9b7d11207b20111a15721109a3f911010d5410a394240ff5e9a10fe51a420f477aa90efb19ba0ec082dc0e4195240e342f6a0dce2e5e0d63938a0ce130140cb920ee0c1f53730bff6ea00bbdfb110bb47f430b0d3fb50a9ebbfe09a0ecc409423e5a08f0e25908e90f460871501e0862177907ed6cb107b0383a07ac866807947bff06b88b4e06b470c406a3543f06472ae005feafbf05fb0c5305d5f1bd05a753f405a6dfb50542a19d05058b9404eb98a004c984fc046bdf420407f82703f476ae01dc3d2401b3b19f018df86c0145eb2d00092a95
  | 6, 1 => 0x2836c60627fd98f0274fb337274abfb126463bea25ee1bc82522fa5024c7f8b824778da8246a27472408d91d23d5f6dd23cd130f23b3aeee23317c972309bfeb226cb2e121445ee9211f71dd2115bf0120686101201eed42201d1fb21ffb1c861f87cfb91f6f909c1f00d7ec1eaad1db1e90d13c1e80f9761e4a4a941d87a4251d356e891ccb3b5b1c9ebf061c3d9fcf1c0ac6e01bf458b91bd81c891b5c57e81b168c321b0d1b9e1aecb0ce1ad5601b1a9318241a8f94651a8623d119a1836e193bab24189f08441875c3cb18647634185a63c11813ace7180cd0b317dd7e67178c958f1763806916dc889c169ce5931634c5b0160d9cdc15ab6afd15704772
  | 6, 2 => 0x3e7f6d323e36e50a3e3054a93d6c64cb3c86a9df3c7fead03c6ad2cf3c1c99f13af2c0703ad6f9ee3a6589763a321ea7394c72b13892c82c3812b3c837f7770b3737f2a737091e3335f04d2435bda8283586c49334b903213468421a336490763354eb53334fd78d333f1ee732f3ed8f324e352e32345cc93227e91a318f0f8231896b78312a7de8310817b530edb7da30b7c7cd2fcf723d2f3849de2f1fb06f2f0834242ef73c662ea1dd492e98b8a22e50ac372e3925d42d79e8d02d76beb42d01e8142cf2f1032cce946d2c84c1d52b9f66b12b186ee42ab623de2a5579bb2a54cb4e2a09762229a144b92964f37e2944ac6c290fc94f288d96f828593af7
  | 6, 3 => 0x552f06555521ae535427109e53aad40d52d97ce852b4817150fefac950ad59b84f06fba94e92f85e4e8b1f7b4e862ad34d2d8f574cf4777f4cdab0d24cd645984cc325754cc0f1634be00bf44bd781dc4b8e10ed4b8c386d4b5f59084b16a4394ae3f3d54a1dbc0c48dd597648d31d3c4848f06d47bb540847982067477d4675470de64b46e5960246d17bfe467ba416460fe51f460ae84d45cc3cd144c742ed44a7a56b4461d9b5445768b843cb86cb436e300a433506b9432ff053426b269d41afc3b741857df241581e3640d3d2fb40c33cf040aecdec409b40864076204a4059253d400706993f880f533f6227b63ef373bf3ebf9dea3e8712893e82e8a3
  | 6, 4 => 0x71ce51fc7199864e714fe513713b986d70fd6e8570faba6e7072c6ac701cc981701a064f6f9be3ad6ea8d27b6e7296996e5b49ff6e1290706e0542876ccc21e76c48703f6c3d6bed6c3110166c05f0d26b828d666b4546206ac894dc6a26d70569167c3867e7d0a667c058c367190829664bb04c6584e9de6574142463dc8c2a615688c360057a556003235d5fb2ea815f8cc7f05f0507f35e3050405e27093b5dfc29ba5dd1da125d79d71b5d52dc855d221cdd5cf67d675caae8c85c68b24b5c23f0fb5c0747185bec97675be8c2f05be4460a5bc731165ada5d055abffd2a596847b65946214b591abfc057cf284357344c96572b817856e38f675556b32b
  | 6, 5 => 0x8e43a4078db8e0828d7d20088c789c418af0884b8aceee778ac7089888aeeafe87c1014287b9eb5f874cbd838738aef98710d16186bcd8c88640cc7785f6364b8569de578551839a85114da184c331938347264982d64163825923218232b16f823093e68175337c805adb927ffa79c87f91988d7f55b4e27f04c4dc7ed2bcfb7ecebd157e54b33f7dd4ed647da497317d8d06c87d59761e7c9a9fe37c6726077ba5df227ba2a7c97b95e0f47a68f9d479fdbab179fc205f79e3ae7c797723eb7919337c78cd3516789a799b7848156d77cd9bff77aabff1769f4d797611324175c2b09a7560563d752d7a11752607e6747055b2730fa3107283ecce71ff48fa
  | 6, 6 => 0xad91e280aa8ae631aa2524c2aa18ce93a8fe24a0a854fecca847932da78cddb4a6cdab40a6cda0dda66ce533a5467a81a50fc15da4694561a3d8f680a361e593a2ee7c7ea2ed6637a2eb78cca2b90a36a22b26f3a1c9f20fa185a95da11e93e4a0df5bb0a08b16eba087c24fa029f87a9fe419569fd7d4329f810e439ec4f0039ebb6d409e30321c9db2aad29d914bd69d144da89cbb8f2f9c07674c9c068fa99a90ad439a485d5a9a18ed8a98a1f482985ff11d97319d2c960fa5fd954e249a946ec96e93874db0936d981892ab65e792704ad79262cc9d91405e29906455ac901c69b28fc34fdc8fbd39ea8f65c49d8f411d858f1b88888f0d32f88edeccd0
  | 6, 7 => 0xe623a451e61946c0e5f7c278e5924ef3e5058e3fe4124a1be2fdf332e1e480afe0320f75dad5f514da382011d8a86159d84d0cdbd831a951d791a9f5d73a0474d64c66a6d52f0a84d5261d26d4ac1292d2064a22d0900629ca5a079fca20f921c9f31672c90e60cbc8164307c5284014c3a90da2c3643b0dc354e628c1c865cbbe9f51f4be21eb6bbd8fbf92bd2835f0bb941f65b96d9d20b73acdb5b679792cb6180a04b5242695b480abedb43bd5ceb3a2151bb37649f1b2edfce1b2d21539b21e3db4b1d91637b19b6037b1420ec6b12f91bfb0ecd28eb065dac1b0501c63af813f23af54781aaf34c10baf0ba6b4aed7f391aebe1c2badafa6ccad9eee26
  | 6, 8 => 0xfef4b7aafed1e092fbd88f72fb4e8a6dfa6a76e4f9abce0ef7ecd607f69d9f46f66348d9f5f5b033f4b3ddecf48a1354f331641bf26c52a8f225b7d8ef8b4f4eed608984ed5f6938ec9bbfceec380517eb9f95e3eb60c639eb592440eb4dbe4deaf565ffe9f2adabe9ac6763
  | 7, 0 => 0x3fdc44103fa382403f719ae03d6d78003ccc69703c43ab603a90ba4039086ce038c83d90378a9f30354f1a0034b3078033f652b033b016d0327232302fedb6702fd249802f1e4a602eeac4f02d4d5e302d3543102baf7f30297dd02028d7fe7028571c1027ffd780278fe440274ed2c02669c5e025cd0870258e7e20237e289022ae010021f522b021eb2720200d1f901fdbdd001ef51c201eb64a501bcf0b801a652eb019d90a6018f86ce018816fe017e3d3601722b62016c7f850168092e0156e832014a5a1f01471fc30146891f0135f8eb0108e5b400ed43c900e587b800b8c26200b358a700725b41005c3e16005c1ef8003b0adb002e01eb0018d2f7
  | 7, 1 => 0x8815aa1087569250857763f084f621e08414fe4083b7bbc0839a6e90820b1fe0816d8510801452607fe429307facc8d07f9e63907e57c6a07ddee4807dcb824078b52320773d4c0075e155d0745ba6307347ee807336962071542fc0714609806ea94d206d7978a06b192b3068d68cb068ce9a40634400106239bf4061ada350610549a060f7308060a0b9f05f7bab905e9366a05d1cf8e05623e9d055de4cd05576c4205564022054d7f99054420de0542a19d053b580f052beb4f0519a7a30514cb0b04fae78c04f44f9804df5bf104d6d93004b80ce504887fe704886bb104851d630481eea304484e4604430eef0426c446041f852204095927040201b8
  | 7, 2 => 0xd8ca62f0d84d5430d8348e00d50289b0cfa64f70cefa0980cd76b2b0caa21390c835cb50c6597450c6122900c5dafb40c5667ef0c352ad50c319ff90c2b01560c2693fa0bf467c20bf2ee4d0bdc68c60bd9664c0bcdd53e0ba510cf0b8e3bd40b81b0990b6d26c80b673fd80b59cc1b0b4c095e0b325eff0b122d8a0b11c6cd0ad929ee0acd14a00ab8cd390ab4da9b0aae89de0aa5dd510a7e02380a676b120a4a350e0a3c32b10a2ceb2b0a24baf10a1369d00a0b8f2909f7461509efadae09b50db209897f46096370c10955cb1209491a73094844210934081409324348092c9001092013a409013afc08f32b0408eb6f6008e2c15c08ddb12c08a68fed
  | 7, 3 => 0x126ed9b21267330812329b62122fb7741228b4f2120445b511fce26911eecd7211b5e8561188c0e2117f196c114dd6df113f3cb1112f6775112ef08911299f831123093f110d9edb1109129210f199e710d46ea510a3a2071096a6c410919241108b24381081217410577c27101e36660ff5e9a10ff3de390fd2a7a40fd255030fd0113e0fc106f00fac6d660f8f23080f7dd02b0f5d88ad0f53fc140f493d710f3a0f230f33c4860f0663670ef8f9200ef6e69d0ee9b3220ee5fdec0ed7d38f0ec8dbcb0eba8bab0eb8ce0b0eb447340e7a409a0e77fb720e68e1d60e4a42ea0e470fc20e40cae10e11d8fe0dd7307d0dbd7f980db71a910db4d8df0daa3f17
  | 7, 4 => 0x16d92f2b16cf2212169c8a1116992b531692df77168aa1d4166cd92a166294c116307e82162e40e116241106160ece6b1605caf815ebbf3715de48a415caff8e15ca007815b3ec90159cf6ac1593336a158277e4158212cd156aa851154ff89a15345fa4151d22ad151558ee150343e515008eff14f41e6a14f0ba2b14b1ac0014a12c09148ee1fe148e6121147a9d641474100e145b70d3144f66101440bb2c143703d213f7318b13f4f66613c34c8f13b5c05d13b1fbce138b0b7a1370264e136d45ab1369e6bc1349eea4132dc4ae132913f0131f7df11318aac112e92e8112deba1b12ca5ad012c171b5129ee869129e4e871295f49c1280c9e31275c53f
  | 7, 5 => 0x1c283ddd1c272aa41c08ee991bf358491be92f8d1be566f21bdf7b8e1bd066f21bc09ddd1bbdcf9d1b8f739a1b75b16c1b6d93771b4d3f551b48b87e1b42b1e41b3ff23e1b273efa1b0127a91ae50ba21acdab4a1ab702c01aa83bf71aa052fc1a64ae881a61f3671a5b607d1a431aa41a2a190d1a258fe919de6ec119c8f676196505da195b27b1193f2056193e208f192d26ab19220a21190add4a18fac2b118ec486a18e928e118e64e5b18e1caf418e0908918b7ea3118a7e6f318a41b9a188ce5741884a5c6186680da18554a081849b63b183ff810181b24af181b0e1f17fb8c7817f9ad871787f8a1176185ea173efb46171f85f81719436416e0cdd6
  | 7, 6 => 0x21ee953921c21e0021b76a4021a4c6a7219c0462219a7eaa214b28e02140ef16212ed80c21239fe921184c8e20fb33ec20f34e9520ef455820de5b0f20cb153b209228eb208082cd206fe496206dbbff206c414e205d3b1d205a50c12029593a201d1fb2200c8a5d1fddc7901fd4e8f81fd032151fccafb91fbfc7921f92d1c81f7503561f4ee5121f2574a61f2275961f2257711f1dfd6f1eb18d201e9b7dc91e94db8d1e8af98e1e76d5dc1e762a731e4b19101e314b761e0de3c01de4c3df1de19bf01ddf9b5d1dbd1c4f1db7f3041dad5ce21d74570f1d7095071d6554501d256b2d1d0dc38c1cfbc68b1cc2282d1c94c9621c90ab901c8561eb1c3d8c5a
  | 7, 7 => 0x2791d41227888f4b27558021274fb33727475e272732f2a426e31d5326d375d52699c1fd2687e3d12682138a26819d6426806c802673da602665a1bf265dbe3226451b6f263a6d282639988f2623335d261b5b3b2619c7132617d27c25f34c0025b2de61257515d42550a85e253d2c41250f10882503da8f24eef48924d6385b24b4a1c42486df6d245c077d2459756a244ab9702424f499241dcc93241a274d240f59f02408d91d2400c3922400757423de1e7e23d244d4239a5deb238af7952386022a237ca80a2361e4f0232d043f22ff0a5d22e25f2722b04369229ca812229650be2281b6692268518c226268d02255c4b9222e0da8222bbe7421fc318c
  | 7, 8 => 0x2c5c23702c28d4872c166f692c0645762bf097842be4680c2bd315132baf408c2b99a3662b8ad0c92b6c6a2e2b4c1d462b46f44f2b43488e2b3ad81c2b2aacc32b1c9f6f2afb56f02ae43e1f2aca87fa2ab740f52a8b07b22a80367c2a6f86fe2a4542e92a40fe1c2a1a794b2a1016182a0bb78c2a0a02e52a05ad5929ecd1b829db6fe529ad01362965411d29218d52291e8760290f114328dc24e828cc44c128ba2c7d28b37d2828a503a928a425e22898fea8288819762886b73b287e0699285ab5bc284daed32825cb36281a8c0b280d43a127c81ef427c3872127c2deae27bac44527b9ea7127b6549a27b1a6e027b105e627ab18d427a8a4f327a0ef7f
  | 7, 9 => 0x32826e46326c7773324e211f31f1902b31e2ac6731d1fb8131c2b4aa31b372bd31a1b368318816903164f1d93135ad323117ffb33102e63230fb662730e888ae30dd78db30c97f0330ae7298309b6680309005fd30069ae72ffbe7302fda60662fd0c8bf2fcd80922fb6dc102fa6255b2f9adf692f4ce4e72f47d6002f34ef302f3483ed2f30afdf2f13e79c2eea2c722ee471a82ee1ef002ee16e7d2e6f48f02e5b849b2e42d5982e3e02242df494572df27b4b2dd642be2dd5a4392db9a3e62d9e161a2d9949ca2d8348ff2d7b937c2d6e39982d297a042cfb673c2cedc8f82ce332562cc277712ca50fbe2c9e63792c981e982c9039bf2c8390072c7270a6
  | 7, 10 => 0x36fade9836faa3d636e954de36df348236d7a2e736cd95ce36ccaa4736bda81636979f0f3695c0743689e37e367528ab36714f2f36434187360ac54235d9275d35d2f2f335c9734a3583b552356836a2355e65563556bd4b35429a7d352c52cc35209b08351e4eae34ffda5534d76d8934d505eb34d0c36334cf09bc34aa014e34a896ad34a48024346b376c3432f04a341aa60433fe8d2533fda96533f2b13433dd122c33dbfa7333ca166033c2563533b91ecf33a7a59933988fc1338bb35b33733214336bb967335bc496334862603347cfe333419db9331a3d1c33152e873305828b32f5620a32f3ed8f32d034b132c8ce8c32adf21a32a89e8a32967aa3
  | 7, 11 => 0x3c4ea3bd3c4920a63c1e86773c0abe833bf468393bf12e2e3bd2d90b3bc8fc953b6903c93b56119b3b515ebc3b49612c3b2b436d3b22fe0d3b07b9423b0135d93afbed9a3ae37f5e3ac8862d3a7061da3a6067233a494ac33a418e603a1b592c3a06a7b13a02fe7f39f1096239cc732239c76a3239b77a3039b75f9239addbea39a615d7396e737739513101392223fc391f1e0a390f9fd53907cd9c3907428e38ff7ac138f82eeb38efe4bf38cd5f0a38a7fd9a388b3807386b04473868ecf23852bb353843b1d6383b2726383395e038236562381f051838182dee3812281337fd72c137e7f2523799c9ca3788321637765d70376d1d163760fa8537157c6e
  | 7, 12 => 0x416b41bd4157157141541f5c4150c317413caa754136793c4125757c4116c04a410d6adb40ea3f90409fdf8e409bfd2a40909ca74080547d4071d7424062802c4061b8be4059253d404cce1940078e7340070b003feadf753fe6b3ad3fdef39f3fcb2eb53f9c45c83f8096a63f3e7e423f2faa393edba7753ed2c1dd3ec8be073ec2ff7b3ebf9dea3ebd7bc93e7371593e72b1d13e63de143e498ccc3e3e98ce3e2fbf323e229e4b3e08decd3dfb65573df8aa513dae180a3d682b863d5af74f3d4e525e3d3cf3543d2a10ae3d2023213d1667973cd245dd3cd17c3d3cbbbbec3cbb73d13cba34043cae3f323c93b7053c79c48d3c7912313c5e0d4b3c56dbfb
  | 7, 13 => 0x46fb998146f4c16a46f22ad446eb1c9846ca86f846bead38468109b6466844034664bce24645cc1f46438f2b4625bf53462408a1460d9ca546026c8b45b9eba24557e9a245502ba94544ab3c4542ce0e452ac1f5452131b244f9244644d36cf944ca91d244bcdad944a0ec94449f92d6448a10834481eb89447d133e445f50184456494644500465443d8ae044210db144189b0943d8584b43cff0d743c5093643c47e5a439d0f55438d6fbc438cbde54373c8be436aa941434de1214348f90a433cf0e04339689d4329086e430df074430cd13a42f21e6a42a020e9429e351d428ab5b9427d426c425f2ac44208bf0241d731a341a8bbb74198f2664175ff7f
  | 7, 14 => 0x4cd14fad4cd0dbe74cccc8d64ca4ab114c76823a4c6024044c0bac384bd18b054bc78bcd4bc1c53a4bb49d334b8b6cd94b8944854b84193b4b770bf74b75a0074b699a734b6606b44b5ac0d24b4399284b16a4394ab752664a990f724a7ecf724a40014f4a2fd6ff4a1ddcf549fc9cc249fb9e8a49eb457449aa6f1e49a72e48499508ce497340a64941d5ec49222e5d4910367f490e26d748f04eba48d1ef0c48b848a948a8944448991d494875c9ee4872ea8a48716d11486807d3485896b3484ee3d7483150dc4823eb86480fd78147e2bd7147bb452547b0086447a8db3e47a504404794e5b9476da1ff4759e97547474923473020504723751046fc6d55
  | 7, 15 => 0x5371a5d0534c76df5319d37f5318b0d852d80d1852ac65d65286a7ae526ec913525a5ec65244edb152322c205203f71351fe70a551e9a08251d0521c51cc898151cc5d4451c45fd151b63576519c60c6519bc83b518d959051769629516419625154b6065152a9c15150ae8c5148299a512714cd50e6fc6a50d3265850d26e3f50d00c7350c343a0509e254f509dccda5090647c508e97e25089445a508848915073eea74fcbc55f4fb8ca2b4f2696394ec91afe4ec2b0cd4eaeea2d4ea3ed1d4e9a3e084e6ea55b4e6207364e5924bd4e3c984e4e2bbaba4e0e72344df4d91a4de2f5b84de0d0164dd63b7f4dbd98f64d5628f44d283e6f4d241f5d4cf96039
  | 7, 16 => 0x59ef7d1e59e7980359db96fd59b91a9a598ab67059892160593222cd591c827a5912c44f591013525903bea358d5ee0358af5a7158a322275876b3cf585ac4e0584aee33582390ff5812d4b657fbd6f457f2523757e94cf757ab76d1576b5a6a57344c9656dc861b56ca85d7569dcbcd569290b256545237564188945618f739561247ff5603c3b355e183b655dbc5ac55d5082055bc0b8755b754a45582290e557be24155727c17554790235533e305552e3d12551e629654fe4e11547e98a85475850454662a5b5463bde3545df86b542eba27541207fa53fc1d2153ddd49153d736e353cf1eb253bc301e53a0914e53a04444539d270f5387d51b53819329
  | 7, 17 => 0x61333fd5611de51c6106611b60ed404460d219f960b179d2609360d0609056c5608f5e8c606d431d6066a9586046f30860230c986021b1516018db225ff8a6525ff738a75ff5dc125fc8ba1e5fbc9cb25fb2ea815fa6863e5f9ab9845ef7d2fc5ec347775ebe0d5c5ea9b2d95e8fe88e5e8ea4885e7ef6055e702ca55e4a17645e0bc32e5df9d9135df9bc255dece5a45dc987855db47fa65d964a845d7c5d7e5d5d06d95d53a8fb5d3dfeb75d221cdd5d1a15335cfb04b15cd5855a5cccc3ef5cbf660b5c7785ed5c52b90e5c38a07c5c30d5e05c157e235bd0e3475bbafdf75b75f99a5b1422c45b0b5c275afd07de5a9fe9205a7081345a02861a59fbf21b
  | 7, 18 => 0x69f4599169bee43069ab27c3697b6b346952dbf6692f84ef692850b668fbbdfd68efebe0689243686868d2de685b5b8a6851b282683394b667de5aa667ccf3a267cbef9067b2cb1d67a7d6646794da4f678a59bf67889d7a677f7e4b6770b51a67570866668ac46f667d6d6d6677288c6666900066627b7c665cb3096652757e663c6d8f66227c5d661d366d65d51a0a65cb24bf6525fe436516361e64fd7b5b64ee4d4a64e3c09c64d834a164bdd3646437a15e643018b164045c03636a6b8e635c3e1b6352e4c2632469c162d4e5cc62b8d1c2629329b16290831d628dca6a626d4ae9624345ff6236ab6b62205bed61f8c03661f7b4bb6174733b6148c044
  | 7, 19 => 0x70706f8b706315a470534f06704789b27028b0ef7015d47b700f2bca6fd1d1596fae8cc16fabe2d76f8b17d96f7f0daa6f711b5a6f469fd36f309a4d6f17c5df6f1740db6ee6d7d06eb38c0f6e94eacc6e94422d6e500f816e42f7886e2c289e6e246a4f6e080ed56deae0596d9dcc1b6d91f2d16d6abd4f6d626c3b6d4e7e7b6d032a9a6d0235a36cf0f4b06cb5f6c46c85067f6c785d1b6c3f366d6c3d6bed6c2a1b106c0da45b6bee20406bb83ea06ba2f0366b66b0df6b4bdacd6b2d97556b2308676b06a1006af0773c6aea14116ae9059a6ade83cb6ad136d26ac5fb936a97f69c6a7063146a5768d26a504e616a42b6226a40b9f76a2b09cd69f45ec3
  | 7, 20 => 0x76cd884f76c6bccf769ea584768eeefb7669b2777652773a76427fad7629898a75d2020475cc89ec757a55fd7579502975701fbd7560563d755e16457556aded75319e58751dbfa6751a029575185e437516ccc874f0e52b74ee2e5674ed724374cca53c74a89817747a71d8746a3c03746247c6745490e97450ef887445fe537416e1c173f37a0b73da2f2e73a08f13737b6ac973725661735fea127315657872f472fc72c45c6a72af9ec672a1824a729380cf729125bb72852b3a725e500472312d6e7207c1ef7203962c71d5b27171aa0f0a7198d8007188ec51716fd06a715e1fcb714f8bc5714ebaa47117d9da70fc891170eee40570dd42ec70b7db52
  | 7, 21 => 0x7d0998bb7ceece687ceaf6287cd3f9167cc1ab0b7c7ac5407c741c8f7c6acb837c512cca7c1eee3a7c037f277bfd5fe57bf9fdba7bda85817bcf57037b9e4d777b9936927b5a24847b58cf9c7b1919e97affdfd97afbd9547afb446b7abbcea67a7621467a74a95e7a728b397a6d1b007a4fe6d07a3067277a26dc917a2105e079ffbd9879f8e0e979f4f03b79acc49279a39aaa79a02b497999d23b7999933d79797bd5796c6c4b79587b997932519678e90016789fd8407892f1bb7842e8087818985b7813a1457802d36c77d68fcc77ca71f777c5ad5377b53b0877b02ce477a24c8977795b357779214777688cb37760b80c7751d8a9771e6e9976ecd3e2
  | 7, 22 => 0x8322e2f78311a5e8830adab882fb090282f8065182dd47928299d2e2829834f48287561e8272000882654400825fcfdc825e1941825e11d28256dd9981f419f981d0c95681c830178172abcd81578cdb8146221d813d9fba811a24fb811017e28107481980ebb40080d9d73f80c561378059102b804a6c0a7fe1767f7fdc11397fd609037fcfc9057fbe68c67fbb106e7fae0afc7fab33bc7f9664af7f91988d7f8d28227f8c81887f8a06e27f8842657f546e5e7f5259307f457e107f19d5737ef646b87edbab0c7ebe86437ebe417c7ebaa8bd7e9f3bb87e868d777e6f5d317e6ea0617e56e81d7e04413e7db3981e7d8c26cf7d3652297d27814f7d1a24a5
  | 7, 23 => 0x896cfed4895f0d40894d1fbe894c8511893d3d8b88fa31b98890c36588824c3d8876ecbf885717d388079e168806cd1f87d5bd0e87c68f3c87c15e6187be15d087bdc56e87ac320f87a77152879bccd5877dd330877233b2870c4a4d870754ad86a2d501868db83e865befc18649cb3d862c67e98621fc83861697d986031b3085e7d68b85da31d985c5214585b6d0dd85a745778591cbce85909413857c8bec8573b8d38571ef1a8544fe248543fbe38526004e851a5edd8514a9da850b341a84ecc10684d3eb7784c5da8e8490848c844694fd83f5e0d783e064f883dbfba983cea40983c1c26e83982b6983821e1a836cbc2e835ab1d783579a74834abb40
  | 7, 24 => 0x91c6c4bb91815088917bedc6916d3873915c9387914abf979111ecf390795aaf906d4561904c5d22903e17e390247e9c8fedba878fc03a118fbff93f8f8620448f7e52208f1a88988f19455c8ece20d58ec919358ec044658ea89f728e756fa98e1599e68e0b23d88e0682918dc741238dc134838d7e1f098d65b9ac8d624c058cc7b7a88cbc930f8cb46a808c818bf68c7d610f8bfb7e1f8bf7e0df8bf746218bc6057d8bc2e83b8ba5e59e8ba3f0f58ba199078b9b32c18b92772a8b8a1ea58b5c2ddb8b0326d88aede62f8aa029168a94acb58a85cb618a6bf9928a3f2db38a05e0768a02514489f01e6889e77a7c89d7bfa589bd57ec89a4bb4b8976929a
  | 7, 25 => 0x99c17beb99bcf90099add41099ad3cf8999ba1b39991b81a998226b099726d0c994e11ec9939e7839936d7de991d534698d0928d98cf8ca098ad5de298aae84f987b887d98693da898660736983f192a97df6cdd97c8e5b397a0c045977a4f749761daab97091f8896f4d86996e5143e96e19eb296cec7eb96c33a00969b6ec6964156e496333bf8960a6b819602c6449577c3e5956d09f3956683d49558f1de9516d1ff950c82c194f3e18994f0ad1094f03bc494d3f54794ae8465948745819429d14e940e4fff9394e7779365b3d29350566e92de7b0592b7dc2892a0e9c9928901b59288e5fb9274a8b192467c239220170d920209e891f2180c91e10706
  | 7, 26 => 0xa0aefadea083d836a07d3edfa02794a49fd68b769fbf0e809fae09439f40d0259f250c5d9effbf619ef14d789ecc7c289e4f2a8d9e4f29bd9e473d1d9e15b6669e0515459e02983c9dfa2d2a9df203b09de028d19dd888819dd15b739dd13af89dbb595d9d9f902e9d71ebdf9d6943a19d524c359d4a6a179d2ee7b29d2829629d1898619d10b89a9d090cb19d01b6ab9ce3a27c9cde83579cc820cb9cc6b84c9c8c05c29c86d3249c5af4d49c5121dd9c3e0a9c9c3d06f89c3b86109c0fa9ed9bfbd3a19bda073f9b8a37a59b197d309ad552599acfb3d59ab0e7549a8728319a7833039a4e5a8c9a415cca9a21855f99fba19499ee7faf99d509b999cc52af
  | 7, 27 => 0xa7624ec1a75415aca73a7872a735dd33a72541bda70d6f54a7038d6ea6eb59a1a6d91fa2a6d23fe5a6a6970aa69e49f0a693f05ba68c2bfaa68aafb1a66ce533a6396b57a62d1a13a6150b95a60decc0a5d5c477a5d0479aa5afc59da5a19cf3a5a19c53a5909fa3a58de344a57062d6a55545f9a53ec13ba509a7d6a4fef5d4a4dcd29da4ce1ea4a4b7c96ea4a51228a4a346f4a49ab449a4998c22a490fd2aa44385a7a3f34b30a3d2a0b9a3498ecaa2f28fcfa2edb34da2eb78cca2ba84fba2aa1c24a25adf5ca25aa8a3a1c901e5a1c86e9ea1c684b7a1a4e638a19fe14fa19f612fa17d0541a16bc44ea1498f86a103a4e8a0e9d39ca0e2e2a5a0b3da36
  | 7, 28 => 0xb11060afb0cadd84b0ac9ee0b0704e66b0654f49b064fe71b04694c6b02abe4fb01c6958b00fb6abaff870ceafa2759bafa08593af89162daf3abee1af044f63aee9701faee0bd9eaed0e38eaebeb821ae82ad2eae6ecbb2ae64ce42ae3477acae1b7043ae0aa84dadcde8e2adbe9f2fadbabcccad76f6c5ad239dceacf5f316aca7e99cac9e65c3ac6c8812ac599b6eac427ba6ac294ba4abf898a2abf6549babcfc652aad9ad73aabdf950aa202d7baa00c500a98d55bea94774daa9413dbca8e50ba1a8c88c08a8b5bac7a8ab7ef9a88e34aea8558b8fa8524a8aa8499113a8438159a8385a62a82f5db3a8123588a7f7c247a7bc898ca79b3de1a7674638
  | 7, 29 => 0xbbf9078cbbe2ca31bbd44f38bb92832cbb8d2bc1bb86b336bb7ac3afbb5e4fcabb2e414dbb02114abaf15190ba3b5ba8b9cca544b9aaa220b9420923b8c3e395b8bc5725b8aa0e55b8a95c0bb8926231b866e1d6b824a4e8b7e5449fb7dce3f7b7a1d600b786ace5b77b56a7b686afd0b6731478b604789ab5cdc36fb5a45397b55e1826b5504faab4c13048b4c08e3cb4b1471eb49a0e12b4994de8b485be19b47fc135b47b286bb4322dd1b3b82146b3b7a59ab3a6205bb35342f9b351dceab33c8ad1b2f4b7f4b2f008ceb262fc74b254918db2225804b1bcbe73b1bb4d05b19dacaeb198d48cb190c845b18aa791b12f2593b12f0aafb12043cfb112330f
  | 7, 30 => 0xc6eaddb1c6b92d9ec6980f3ec5ee96d5c56350cbc546c32ac53a0b19c5316282c4fd6990c4ef0d82c4dc58fec4aec7e8c46b2ddec4209fdcc41c0979c413a21ac3608e1ac330c3e6c2ec2709c2d4d0bac267ed43c25456e4c1ef612cc1e95167c1e82bb4c17b78fdc15b09bfc11705a3c10e602dc0ea4967c0e125ebc0e0d8f5c0de5671c0d63e63c0c3924ac07aacc7c0355850c0260860bfe1eb4dbfd76168bfd4ff32bfc304d7bfaabf5cbf9ec203beefc134bec37e7bbeafd096be5e0f4ebe535032be4ce69ebe455178be410ebebdb5618cbd5ea95bbd19dbc6bce21638bcddff8dbcd77108bc4a2129bc3511edbc1cb8a8bc19814fbc190613bc0efd9c
  | 7, 31 => 0xd5ef918dd5d5e635d5895178d56899c0d4815354d453fd55d44242f1d4006f60d3f1c463d3ad9db3d3490966d342e559d2af468dd29990fad1b0f51fd18ecedcd091cbe7cff582a5cfed54d7cfe67b4fcfe03210cfb4ea6bcf9efa22cf665d0acf328514cf278b49cf15ecbdcee206adcedbed26cec38d22ce7dde70ce5bec60cda6cd9bcd912729cd82ee32cd70b75cccd1f86acc5cac43cc1547ffcc096c69cbd25794cbb340b7caf6be9fcaf033bbcad8cfd7ca31d97fc9ba526ec9b9d25cc9acca45c945e896c93f43d3c8e37f5dc8d9995ec87efe4ec870fa66c85bcb40c836ce1ec8348bd5c830eb1bc814f69dc7c213fbc76e83a5c7362773c6f4c8c2
  | 7, 32 => 0xe56c5861e50f684ee4eccdd8e445150ae36adcf2e31b808ce30525dbe2c8a21de2b335ebe2ab541ce2a064ade28edd40e272ad8ee24325bde23dfb74e20ec390e1fb8feee1f4a98ee1b5aee4e158f235e1448323e13220d5e12b2adae0a3d953df7698e7df305d76df196c70df16734adeb2f510deb2ce31de92d38cde576c52ddb14f96dd623998dca2e79bdc8071b1dc801079db8d9255db8adf7cdb41f86edae56bd9dace6dd3da45394bda09a41dd9f2f735d9a35eccd99ac651d97d33eed95c60dfd91c66ffd911d691d8ddec04d859a852d854f27ed8371392d7dced9dd7cc33bbd79c2651d743fec3d70a5e9bd6da5928d63dfd9bd63c924fd5f38ea8
  | 7, 33 => 0xf584135df57c9fc2f55c25fff557a31af5385c8cf4fd1b90f4260f38f3c5dea7f35462a0f267c4f5f225b7d8f209136ef2070a15f201f1d2f14b22a3f1124300f0e84a99f09e59e9f0534a99efa3afcdef8b4f4eef2c747bef1cb800eeca0b42ee93f1d0ee7c0b8aee74e4eeee39fe6dedec0b57edde9266ed57678ced3f5451ed1faf0ced030936ecbe1f43ec3d2dbeebbd6d80eba221e2eb9aab1beb4dbe4deb2c561beaf3c6b9eae0a57deab31e45ea99603eea62a668ea58e57cea3e65e8e997a16ce983a793e8c0d921e8590283e83c8e3be83a1277e76204e2e750c3efe714a3fce6b31ef7e6ada6d3e67f1d60e6400815e614229de5e062f9e5d748b5
  | 7, 34 => 0xffc7c7e0ff693835fef86276fe3d7b8afdec6777fd82b236fd7fe303fd76c08dfd569bcdfcdc051afcb4572ffc582c3efbdb921bfbd88f72fae25c74facc2ed9f9eaf6f1f9473db9f938a25af8c3fd19f89c8cd8f85bb309f813675df710012bf6b0fc09f641b1f8f59fddd4
  | 8, 0 => 0x146ba58e1455233413a53d6b136531fa131f7df1122c844c11e4b934117f857510f09dc510e6e94c107fec2310333ffc10172fd210124d650fa167560f2c21390ec4e3590eaa8def0d53246a0d50289b0d2b6d5f0d18496c0ce4034d0cd76b2b0c6122900c144c070bcdc8410bc9a7b30b6c7c7b0b1fa5300b0466250ab8c1990ab47d0c0a8682e50a76f77f0a2ba6ea09c074d0099997f408ebb1c0089e5611082eedda082ec85a07c71ef907baa29c076b9df5076984ea07473014072ece3306ea94d2065255c9050e399904eb14c404b12887043e32af03bd77c4032db16d02e41be102db0ed302cf878b02ba284d0254648e022beda2016e6ba100aa4bb9
  | 8, 1 => 0x2bf4ef9d2b777c1a2b1c9f6f2a7b9d122a2e7ee62a2e64482986f63b29767f7728f9a021288b4b63285c4d582817c8872649f7a9262de70725add76b2592e8422559cd312536e24b2515433d24b4a1c423bbeb80230a1e752295353b222df8592215779e214e8c0c20938af6208341592023f5f42013f7481f45f88c1f2e6b4f1f019f701ebeac0d1e6170631e52c7bc1e151ad01d9823f71d5335221c8d9c291c2bb17b1c040c071b7d41671b73b20c1b5222fe1b0674a31aff720d1a84e4be1a258fe919bbc92a1908cf1f18c7225318472a3e176dc61a16d3935a169b662a1533ba4b152c7417151c1d8c150ec2aa14e01fcb14b69fc9147d4bac147474a8
  | 8, 2 => 0x3fc10d1b3f72752a3f6f3bfc3f57ed133f54bd343dd5d5d53da1af303d9591df3d5afbe43cfb59403cba18c73c9e07e53c93b7053c88bab03c71d06c3bfafa423bdcb0373b1014283b0050263adfe42b3a83587a3a5366c439d4951e39b97409392fcdfd388d7388383b272637f559d337c9c3fb37c2c53c37bb1398375eeb7f367e2d8c366fe84f35d5172535877dcc35489a2a34871feb347bbf6833e1b7943392d31f3247f56c3229bb8f3117ffb33115336f3083d803308336242ff5e1442fdc50ef2f8e8f4d2f16662e2ee7105b2e6398882e556bec2df1ca722d9138982d33f9752d3138ba2d0d46bd2ce688d82c3f529e2c3eced32c0a27d92bfa44df
  | 8, 3 => 0x53dc483553c79de452f0ccb052ae6a3852776397527748f951f6229451bf6428516f2ac7514e062050e519a450d16f5950b2e07b4edc839a4e95a9bd4e92dc5a4e9130f54e5924bd4e2bbaba4ded082e4dd2bac44dceb5854d9e35834d73fffa4d7209674d5d3ce54d16b6164c68960e4bce76dc4b6e49b24ab951ba49ea2e4849a72e4849a27765494e9f8248ec4b33488997e348491b2c482904174820d57c478cc9ec478c1c82473799a04725220847242b2046b295b0465dff814609b0a345bb74dd45b7ac424561b8ea453fd8c744894810446e740b4425aaaf43b6e82042c1b1d9425f2ac441cbf2d741b5516f41672d1640a4db714034da113fe011bb
  | 8, 4 => 0x67a8b2e9679571d2677bd41a66b9846366a48b2d6561cb0a65602ca664b5df4c64b5c4ae64af2ede6432ac736399af826358f8d962f3cb2a6264520261f6d27b615360ba613f626660d3977e60d1580f60a9e837609fdb1e607177b66069e45f6001378e5fdc9bbc5f9bb89a5ee842765eb04ac75d1aa7b05cfe7dba5c9b13dc5c52e66b5c467e4b5c1ffd945b9905c75b600a505ab09c6d5a6b63795a624b4d5a5e76ae5a3d661c5a018edd59ec566d596e25185919f67d58e0a96458b6b6f8589c7b3658297c2e57a7e989579ddafa575d5f3b56d868085657a5ce562e68c055cd868b557a1d6b556af7f0554c4e0755360c505533e3055489864554857694
  | 8, 5 => 0x8114682b80dc6fe980ab6847809f3ad68042083b8024707a7fe3fef07fae0afc7f546e5e7f0040ef7ed093617e0b9a187dce62717d7ee0797d43eb207ceaf6287c7eab267bd049db7bc249377ab941ba7a53ab27796e052179606c737907f02478fcbddf7831b7be77c71e6a775d16b1766bfb7575baee1875970462755b89d5754a03a074c6474174c30bd373bd8ac473b39f1271d28de971a66edb7112400670c7e106701cf62b6ef8b9a66eb272ec6de012fc6d9e86056bb0e3bb6b8a0c046b6b37b66b69641c6b0314376ae9059a6a9de1476a62e1f76a38e8966901ef8968fd90c1681bd21c681a276d681178956802048267fe6b8d67db7a3667b89920
  | 8, 6 => 0xa0bce93ea06e84d9a05bb48e9fdf19a49f4c9b4d9f0bfbd39e4877dd9e40400b9e3f26d19d6de01b9d2f2cc09d0e3bc09cfd7a789c96a1ba9c8c09a49a18b1df9a14dea9998983379885f1549715f80b965df89c95e76ab694fa4fe794f2c3df93e79497933170ce92e6c5f892c354ad9244fcf891f21f21913ebca4906768508ffdc2928ff4c1ad8f4d25cb8f0269148e3e17e68e3009248e0dc23d8d3b624d8ca592208b6c703c8b46b88b8b3a584b8afc93f58a59bb0289c516a28900634588485bfb87f969cd87cc1e63875c71318649cb3d85420d498527401084f8c50f8466218a83ffa38083c1c26e82b4482a828abfd281d80f63816367b6813c9c59
  | 8, 7 => 0xc5ce18f1c4d36ed5c4cc9260c4573e7ec44c7708c3ac9e2fc2a1d1f0c26dc188c1d2ca17c19b2b03c1730595c14197e7bf6b07b4bf4a0935bee9174fbe16b75fbdee6d33bc951576bbd1b492bb868077bb2ed8d7ba59828cb91cf89eb866e1d6b7d8c7e1b74461d5b72b7cfbb686afd0b542dd97b538d07eb4888f23b4117303b3d702d4b38f9d3cb351a39eb2cc7709b2c6616eb294f320b20dfb53b1a04c49b048aadfb02e3511aee6ef2aad654d41ad2cf727ac3e03f5ab757b7ba991ac02a98d55bea8c88c08a840e5b1a70cbe18a6a63e66a66eabf9a623721aa5a19c53a52541ada4a6f237a4166dd1a2272630a1e5e695a140e4c9a12ea253a113b3fd
  | 8, 8 => 0xeecfaee0ee9ed7b0ee11b441edf40bceecbe6c59eb8cf794eb4dbe4deb3c7d5ae9f84db0e9a74482e9317c5ce8c20684e88a3dc0e6b45b88e68a9263e6557e46e6532843e5e062f9e5bf2ef5e4a5b683e3cb6756e2ae9235e27ba15be0f9ff72dfa49711df7698e7dde57a71dd9eb97add53c111dcf157d8dc70d9aadc4561bddbff3759dbd7bb68dae2a5ffd890fd71d8105caed7855a6cd731fe7fd6fe3960d5c899ebd3d30a50d3a0fd88d2b0e20ed2af468dd247a5cbd2453f67d227d0dfd1e411f9d1509890d0cd98aed0a2edf1d0998ab2d05e714acfe750e5cf42a826cd62a01fcd152cf2cbde021ac9acca45c98f21d2c8478375c7916cc1c752dc9e
  | 8, 9 => 0xfe264b1efbf60d31fbd52950fb2ed2c7fac139c4fa9cb574f9b50ac6f904ca64f82e31b0f6ac8fc7f4db4cdff3182de6f2b5c4adf209136ef0a9d8aef09c931ef0533a38f0269217efa7ec47ef508a3c
  | 9, 0 => 0xfc19eb1beb4dbe4de6675ac6c20270cab2d2a8958f3271f6812fa48b64559dca5e4e04b84d8e30d0246efac40617a70d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1c2060000000000010004090009181001842340e302000040301c6040060484048c08000000046881801192100e30200032469186040031016134c080000000000040001a454843020000000014208000000004840c0000000000037650805909402ec21a0b2188040000000038413b28602c86a0176480058814028e30246818805d93101613500bb06082c602010000000000005000000000c2080000000000003b28202c82a010000000000003000000000000fd90101610500bb26002c60a010000000000001
  | 1 => 0x8a01c4040041016414c08006a9a809181000c130012302002100b212604003540a048c080060a982098100195130023020032a420046040000000008424000101c091810000000012100001320a00c6040065081018c08000000003081800193501230200082200246040015454048c0800000000708000000000111070031a420246040063115008c0800c2102091810018442402302002180b21a6040021484048c080003014011810000a03812302000000000c2000030416300c0800c49820118100118524c1302
  | 2 => 0x31a420046040036440048c080084a1007181000c13000a3020000c0502460400000001444200082a0807181000981540e302000040501c6040040500028c08004a12a011810001a35440302000822001c60400304c0018c08002a8a80718100000450022020002a030246040061081038c08000a828071810005515002302003008a81c6040000104038808006c8280918100019250123020032a420246040065109018c080086a18031810001913012302000000002220c000180e048c0800c091a061810011445402302
  | 3 => 0x29aa2102604004350c008c0800ca90807181000d5350023020031a04a186040030514300c0800002080910100055304c0302002000b2026040061149304c08002c82c849810008c0588d3020032a2001c60400624c1018c08006002c609810010d0590c3020009a260046040006494038c0800c089807181000000000000200308848246040000000028424004691809181000590588130200034a0908604006108d008c08004290807181000812000e3020012a4a0246040026055008c08000010809101000000000e109
  | 4 => 0xa21024040000006008808000022a409010000002802202000004a8044040000140424808000028086901000004508d202000002082440400001140188080000100011010000045484202000008a90a404000000a038808000000407101000004000a202000000a00c404000000a048808000011a461010000051109202000002081c404000001640080800001024010100000059012020000026824404000010d430808000028242101001893040a302003126098060400624c1048c08000a828091810000d5004d302
  | 5 => 0x120000109008808000022a60901000003000a202000000010a2060000015048808000002805101000004000e2020000020880404000014d210808000002a26101000000000a103000000700c40400000c1008808000000c09101000002350c202000000702440400001150388080000182051010000040500202000000601c4040000085210808000000409101000002040620200000a481a404000008d008808000020209101000003500620200000a011a4040000014038808000020a821010000041412202
  | 6 => 0x4081c404000004d03880800002802690100000350122020000001014404000010d028808000001a861010000041002202000004281c404000000e028808000020a07101000002500e202000002001c404000010004880800001aa091010000035440202000008481440400000c13008080000288469010000035002202000004681c404000014c424808000009a03101000004340e2020000080004404000014d41080800001a80510100000420122020000084a1040400001090388080000108071010000000048100
  | 7 => 0x2082040000016204808000021a01101000002540e2020000007004404000004d034808000002a071010000025500202000002a00440400001414208080000000420810000053081202000006a8044040000085008808000012a091010000020402202000000681c4040000081028808000022a26101000001540e202000002a824404000008d018808000018280101000004300e202000000a024404000000603880800001000710100000524c120200000a620a40400000c0008808000020a051010000023412202
  | 8 => 0x4a0044040000000420400000000005080000002550c20200000428244040000054038808000011a421010000010012202000008a89a4040000055300808000002c2690100000404062020000086004404000008c038808000028242901000002340c20200000001902000000002018808000010801101000000180a202000006080c40400000c0048808000010242101000001550020200000a2982404000010102880800000aa0110100000414022020000006824404000004102880800000aa861010000043006202
  | 9 => 0xa0a0840400000c0018808000002c601010000045081202000000b20a404000014d42080800002280510100000454c020200000409804040000114104808000011a05101000000588d202000000a9184040000094048808000011809101000000590d202000008a180404000004d13080800000a809101000000340c2020000060824404000004c0388080000100091010000045480202000000b1824040000101008808000002c86101000002041220200000840044040000041008808000002a861010000020500202
  | 10 => 0x1c20400000001304080000000030810000000040102000000020a2040000000028408000000009081000005048d202000002080c404000001610480800001aa801010000045402202000008a09a40400000953008080000218051010000013402202000008280c404000010803880800001aa401010000042505202000008a182404000004c048808000022a201010000043412202000008000c40400001090488080000118011010000042406202000008602440400000c9134808000021a031010000005909202
  | 11 => 0x6081000000000d102000000011a2040000000420408000000086881000000008c1020000000212204000000040440800000002688100000000c010200000001822040000000104408000000040881000000000210200000002002040000000214408000000040081000000010c102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x844200c07824100e070100e0e06830160a0481c0c08038180a04018080200
  | 6, 0 => 0xd090462311038102110038101f0f074061c0d80028110d05432130c05c2c110a8502612
  | 6, 1 => 0x16848222c158483c1f0187c08001300000060204854290401050040f89c08000e8981025
  | 6, 2 => 0x11820763a03810722a1c0dc6c08030201035070d02433040446408188c0002d178100e2e
  | 6, 3 => 0x40000c4723018060e228c488430f81884410f83880060f80c3c061f8d000311f04c7a3c
  | 6, 4 => 0x98002a4f18938244d0f01c0c000f0549808088209631250000c072487c624409920841f
  | 6, 5 => 0x70600c1e2a0380812018640e030f8a8081f0014c6200088d80e2300048a40409844a250
  | 6, 6 => 0x40f0385d1d0c062160884406122e044b612198203c5a0880cb2072c04cae56280102655
  | 6, 7 => 0x980092040399026631418806233083810040f00c4a06091801c040417c243f040c4005e
  | 6, 8 => 0x40382604349a0c01f1104c0c1f0201072130004c3e6733078a04f098cc3e650201c0623
  | 6, 9 => 0xa9ac0c1207000241f369b0265b2807c3e5c089ac26070308c26132d8c46846350201041
  | 6, 10 => 0x40380e3139150680e0f0381c34000381034091c40c03130909613088101c700984cde6e
  | 6, 11 => 0x4080681e2f8181c120f0183e04000d00c030200c3e0e0a9d04073040c4ae04021541015
  | 6, 12 => 0x3c80082241199c08130f8106665168101c780719008003b848101e3b120ea62210443e08
  | 6, 13 => 0x1a9f05e113d04c527b0f84c0c7a090b410001a0905213389280c11020181004169a03c12
  | 6, 14 => 0x409e0480409810001108a0022071a1fc6a6e1184810040f9b40023178441c123f1f41c5c
  | 6, 15 => 0x71e81c0830020e2031e0f00611358b4663209810b631411d4221108948441b3a0cc0c79
  | 6, 16 => 0x1e0c06c090ec82840901068111f0d0a414020483c12088790612361b01047
  | 7, 0 => 0x46a300c1345a280c890007c0c080f01910110304822060407806080421d0c85308183c08
  | 7, 1 => 0x4d02008854ca602a1e2500d18000225d2c1e4aa5006040f24d24070001922044823c008e
  | 7, 2 => 0x5321d4aa4519b010065128410a0020113e9e0a9b02215088543c134e800d89c03039361f
  | 7, 3 => 0x5901962b0512bc08030a8793c86042b95a23020555812000183cab022a952005429d1c15
  | 7, 4 => 0x32e570b1362dc2ab60f0103c070187cd8045a8202211018100c1e5a0b40c0403079661f
  | 7, 5 => 0x5780d7c04042500c045eadc0c13020002a005e1b17634360543c1e0201022915d0180804
  | 7, 6 => 0xf2dd58060304942c2040780c9e0f01d82bf021b17211602d81c0046a700cab5a0797e06
  | 7, 7 => 0xf31c0c080701022006300000bb5101000c547310080e0f0797e9261838089b02054d891
  | 7, 8 => 0x734000060f33d76a109b3806b10333406cc000545a911a01022004cb2c68066501192c8
  | 7, 9 => 0x6bb5c06d60401022af6ab5006850327c08d3000796211691b022d1618458a1e118797411
  | 7, 10 => 0x188100615188193a1511811ba1e08b700cc0090100c0464b6c080402039b4060f365b000
  | 7, 11 => 0x67b883c9f1a038629f360795e065281806e1702d9741f08848081e0037c3c036f0102213
  | 7, 12 => 0x3ac3cb5753a406007401824e773394001103019c8064338c3c125b8193c15118110c04
  | 7, 13 => 0x78384d815093bddc065b2a43eb604078d8034888c0834563b5d8d10f2142234470100804
  | 7, 14 => 0x7a8397c347a1b02200458103c120ab9dcc797981808b704019e404470443e0404079e297
  | 7, 15 => 0x1a3f41006760543efc7daa83c157d2b02a8f018c422f9020115811023e006067b821ec1f
  | 7, 16 => 0x201c3d021a3b5621e0240424bf030003c0080045fe1e038003cfe08ae9281e01a182203
  | 7, 17 => 0x72f8081e830220a1e0207d12084a4119ae15a87810f5690447e040f8440d03428483c1f
  | 7, 18 => 0x8b0c10a13080e1c1e364361800858121408044242a6c0f2d1a8cd01856108d4e41c2296
  | 7, 19 => 0xf010d8af5405608038800d18120226832e6030c4070c470102a0854801cf0f798442208
  | 7, 20 => 0x8b01000048ac51cc5080afc2a8c08c4c3cc34905422340400e241588b3408037022d3608
  | 7, 21 => 0x247638008dc6c1000474683d197343408b50f460266c7e45c3c150f2e982005a8006211
  | 7, 22 => 0x9181023220401822040000e429f0348008085087a18500227008068fc1408118f2a4101e
  | 7, 23 => 0x8b58089c00498d8fe482dc061182079be041884a4af3920182a04038785a6c070200806
  | 7, 24 => 0x5d011361e95215630e94bed6ce69434006080349c6206672bc081166010060618bec2200
  | 7, 25 => 0x89420c120f0442a125c8112c9e548459c158b81808505b822360886000100657a216a6c
  | 7, 26 => 0x8e81c08f5040012a06020465c1f48a49580808a403c0608a31feaa4b3f65b2c0a9b25692
  | 7, 27 => 0x6f48da0045201162070407800040f8110c044e80c631b0304572ba0208e5e990f078104a
  | 7, 28 => 0x970440cb01180c06b55708d181e089b0232f980000807814b4001e5287800ce03338101e
  | 7, 29 => 0x880c221e0f0116c1e022fc0c6c092782a3163b1e351d024a0091e03011d2c3360493c06
  | 7, 30 => 0xc85462900f044080802279820002430221e020783c064a4c809310701d9c505e87806bc
  | 7, 31 => 0x470c4073103a5c0815020443c990f2304607688195c6c864cd2206933d15806532c5e21e
  | 7, 32 => 0x9a0d068120a88d380e098442a0667844c2dd682503c3101819632c01855780809b2e6400
  | 7, 33 => 0x1a0c408dd6e39c10c96d811b86c9a8442ada02018d8866c819f2080231142d3760180804
  | 7, 34 => 0x1ac5ea11090180d1611a70a00404011d1381a2a5ccc475b8426119bcc9441e0301a6c04
  | 7, 35 => 0x8cba52009c80e00110880c08ee0cbac3c115900c10e6021b02a134f06406e4000102600
  | 7, 36 => 0x9d848d81e02251251901845e739034300c234880c3d1e49012752777844061e044e51c23
  | 7, 37 => 0x8104c46110408c0c1f092ba7cfd0f0780ca24fab008b15080d5b3d460791adb024a4633c
  | 7, 38 => 0xf2c5629246cfd12040f335ca08024b022940201806117fa1400230f27c00110f129d81e
  | 7, 39 => 0x6907962f00429008b403ad9d4047d8210c007fd0411405a8200808604a8220450b0c24b6
  | 7, 40 => 0x4a82008084db0c0c04042bc0894560443cb15f848069a5b846841e09b4010060c87822ce
  | 7, 41 => 0x860103c0408b50091708b481ce67f8103c1e0f1b0002d48ab009158580e270b018107e92
  | 7, 42 => 0x8ae2441544a7c08154a0103d25018020485732bc228e0988c3c1169810b51a08d083c1e
  | 7, 43 => 0x46078094378810080458879a2130037c1c060207822154b2bc0c311f8100803004283c15
  | 7, 44 => 0x30205ab15b2243c040ac280c89033425415072d800aa67020001e070782a1e930180800
  | 7, 45 => 0xa23cc1015040181006000128003462700c00040112c044782154aa088556ebd7d2dd0c1f
  | 7, 46 => 0x561b02a1501cc03c6c97b983c15022351c000acdd54f648822194504018461e042a51204
  | 7, 47 => 0xaa34113b030483c085787d294703bae8c03002900604360457e8c0f12a48a9033e924eb
  | 7, 48 => 0x364a91c1e28055ae2d088c552060f018232802022911d0339d4279002486804020396a1e
  | 7, 49 => 0x9f4e43c1e070205a1e0f30c0c04030443c080452c22007584d406c0f01295490042d8004
  | 7, 50 => 0x2055280658ce410cd1a044089b36010001102045a62d188195234570795e6c040002b4c
  | 7, 51 => 0xf1b29804040226b110aaed18b9718d13e9290879c8043603a300446ad40734a68556339
  | 7, 52 => 0x42d5721e55c9c269b0300c3c11022dc32af0701006319b078086c098542406a2019fe04
  | 7, 53 => 0x5c8783d4e0987808aa0f07826d961c5822064fbe524048730c221f0cce10d0508be00741
  | 7, 54 => 0xf2bc101318ae68011088542a31685380951a83397f4ca201272aa08abd5f214608e9e1f
  | 7, 55 => 0xa7a5808119e07810a8578783c15361e43e060f0111c0e68c656003864e408b175adc2b4e
  | 7, 56 => 0x99b12800771b03d1b030192c31472c5dedb77812a691360495a069e87c248f020200952
  | 7, 57 => 0x1a53c5a0602012aacb5f878080802054081e58ad1420e0acb400fc020393f0c0f550061e
  | 7, 58 => 0xaa8406f1618103cbf00079768a4fb7276045481008ae08b403cf1511b228ce998100815
  | 7, 59 => 0x2238060600289190c0f2356f32022502203030791c007bd083c06363c4f28e041b02a0e
  | 7, 60 => 0x31b06896073100804070783c03074fc3c91020003c1e4f818010a091e40004020485aa1
  | 7, 61 => 0x43803c317b08c2415622dc114502054d8048383988610f25986b349abc46110a8203c8e
  | 7, 62 => 0x201aae040a811c156498183d3901a3407184a4ac012ba3a90109109548c2060228800fa
  | 7, 63 => 0x6701a56085f8180c000405422aa034f80c110207a96040f4b40c1558bae30049c819188e
  | 7, 64 => 0x938000c11693c43c0495d12228c01b8d42039f00162044705406068f51ab0110351d9c19
  | 7, 65 => 0xa004408060acb468bc798219c00550199c060aa3a9ef10f1e6960602054681e87001e206
  | 7, 66 => 0x858111c6c83b39fe6c0244c2a8e1a01022150a81010e69cd491c8e58a44681e853915e04
  | 7, 67 => 0x61bad413203056760e021b00804034cc08f50f07824a1022b42aad08b168c06718780894
  | 7, 68 => 0x483d0c5fb0d9e1558cf40c969c280d8120f391fa15031b0c21e0223a8cce
  | 8, 0 => 0x540766b28180c08005900800b10203c040258ec561b0046bf5eaed70061eadd68d959
  | 8, 1 => 0x358c0c04025900d69035740d66045a2b35f0359c0804af0103c0603012bb6708818d960
  | 8, 2 => 0xac812dc04b40183d5db25bad36d0f5b0115f023fc115ab58102b62af8443d59035aabe00
  | 8, 3 => 0x58408ffb23d6b56db7d86cd65b5d84d96202595ea04ac87aba6c03000075ab55ac3d5b
  | 8, 4 => 0x3001eb6a0f576b2110301aba0402591ff5a3656ab604030103d6e0f56ecc0403012b55c
  | 8, 5 => 0xb7846bb68365a8226c0f01ab815035b80c1e7ad9ac46cac87ad36f020183d63b3846c35f
  | 8, 6 => 0x35683d63b3812c959b5810096304584101503012bf6a0200ed95dae0103d6802078d81e
  | 8, 7 => 0x20100d5d04012dc000a822d15bb1046d41eb80180c06025900c06aebfedb5a36012db6b
  | 8, 8 => 0xb35b6c2087fd8ab55ab70180c06025aeb2f508878d806acd81ea1e04010081e0301ac61e
  | 8, 9 => 0xb704408f5afd7ab2110201aca1e025a43d65afd90081eb11b0235aaddc6b959b301ac96f
  | 8, 10 => 0xb40781004b4d86dd5d01822b604b35700963b3d782a04b7d90095f025743d6bb0d96ca04
  | 8, 11 => 0x2022da1eae8003c04033fdeb5aaedaeb46cb3586b35d0359ed3620357ed9600f012d004
  | 8, 12 => 0xb70100004b7bfc0d5a0001ab563b43d6b35901812ba04b2580061ead8540c1e0f57ec963
  | 8, 13 => 0xb5572db5c0f5680806025bed7670357dff5b033d6d764b6812d01e08dac3c03b301ab804
  | 8, 14 => 0xb287ad004033fc2b5a021b2b559b259c0d63ae8103d6cb05baba1e0f576b762af8100164
  | 8, 15 => 0xf572b35d0456c0d5bb7878d96ab25740d5a7ad66b96b0f576dc04af576d75ab158808ff
  | 8, 16 => 0xa8100c1e035bdfe1eb11b1eb6303565fe040f5680967b63feb55d0f56c2204033fed95a
  | 8, 17 => 0xb71b00806b756cd959b707ab21eb25a2d16702564116bb1576b559030103cf5b3d9ed159
  | 8, 18 => 0x23d6bb5ab7565eb5dad5643c6cb3812b2ffb3d92b406
  | 9, 0 => 0x361b0d86c361b0d86c361b0d86c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 1000003 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 1 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 3 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 4 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 5 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 6 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 7 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 8 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 9 => checkCutEntry dom_58 roots_58 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 1000003 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 1000003 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 1000003 zs symsG zs (hk 1000003 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 1000003 ys h symsG ys (hk 1000003 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 1000003 pool6G cutHitH s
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 22 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 22 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_240 : ∀ i, 240 ≤ i → i < 251 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 240 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 251 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240))))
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
private theorem z7_768 : ∀ i, 768 ≤ i → i < 782 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 768 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 782 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368))))) (range_split (range_split (range_split (range_split z7_384 (range_split z7_400 z7_416)) (range_split z7_432 (range_split z7_448 z7_464))) (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split z7_528 (range_split z7_544 z7_560)))) (range_split (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))) (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768))))))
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
private theorem z8_272 : ∀ i, 272 ≤ i → i < 286 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 272 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 286 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 22 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 22 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (863301122598242952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [10]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [14, 13]⟩, ⟨.and, [11, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_130399__k11_aux

theorem PEqualNP.Outside.V_meta_130399__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (863301122598242952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (863301122598242952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130399__k11_aux.upper, PEqualNP.Outside.V_meta_130399__k11_aux.lower⟩
