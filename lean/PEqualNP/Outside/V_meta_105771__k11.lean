import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105771__k11_aux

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

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfffff000f0000000fffff000f0000000fffff000f0000000fffff000f0000000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_78 : Nat := 0x55550000000000005555
def goal_78 : Nat := 0xffccffccffccffccc000c000c000c000ffccffccffccffccc000c000c000c000
def roots_78 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_108 : Nat := 0x1111000011110000111100001111
def goal_108 : Nat := 0xffffffffff00ff00f000f00000000000ffffffffff00ff00f000f00000000000
def roots_108 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_113 : Nat := 0x30003000300030003000300030003
def goal_113 : Nat := 0xffffffffaaaa0000ffff000000000000ffffffffaaaa0000ffff000000000000
def roots_113 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xffaaff00ffaaff00f0000000f0000000ffaaff00ffaaff00f0000000f0000000
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffffffeeeeccccffff000000000000ffffffffeeeeccccffff000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffffffff00ff00fffff000f0000000ffffffffff00ff00fffff000f0000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffffaaff00ffff000000000000ffffffffffaaff00ffff000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffffaaff00fffff000f0000000ffffffffffaaff00fffff000f0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffeeffccfffff000f000c000ffffffffffeeffccfffff000f000c000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_60
def pairsG : List (Nat × Nat) := [(12, 28), (12, 44), (16, 48), (20, 28), (20, 52), (24, 28), (24, 56), (32, 48), (36, 44), (36, 52), (40, 44), (40, 56)]
def r1sG : List Nat := [12, 12, 16, 20, 20, 24, 24, 32, 36, 36, 40, 40]
def r2sG : List Nat := [28, 44, 48, 28, 52, 28, 56, 48, 44, 52, 44, 56]
def mpG : Nat := 0xfff
def pool6G : List Nat := [39668522163248]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe5991ea5
  | 4, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x11001100110011008080808080808084444444400000002222000022220001000100010001000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x4634
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6331bf8007c003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b73bfd6afd52b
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_60 == dom_60) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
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

end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 5 := S_60.noCircuit

namespace S_78
def pairsG : List (Nat × Nat) := [(2, 66), (6, 14), (6, 70), (8, 72), (10, 14), (10, 74), (12, 14), (12, 76), (64, 66), (64, 72), (68, 70), (68, 76)]
def r1sG : List Nat := [2, 6, 6, 8, 10, 10, 12, 12, 64, 64, 68, 68]
def r2sG : List Nat := [66, 14, 70, 72, 14, 74, 14, 76, 66, 72, 70, 76]
def mpG : Nat := 0xfff
def pool6G : List Nat := [74792762755138, 74809841959496]
def xsM : List Nat := roots_78.map (· &&& dom_78)
def goalM : Nat := goal_78 &&& dom_78
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb8cb76a6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00000000000000aa0141400000000000014142222000000000000222255550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 79 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8cc6037f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafacd6577fad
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_78 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_78 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_78 == dom_78) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_78 goalM u ys) : RunD dom_78 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_78 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_78 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_78 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_78 roots_78 goal_78 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_78 goal_78 := by
    have h0 : isConstB dom_78 goal_78 = false := by decide +kernel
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

end S_78

theorem low_78 : Lower dom_78 roots_78 goal_78 5 := S_78.noCircuit

def isoMv_108 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]
theorem low_108 : Lower dom_108 roots_108 goal_108 5 :=
  lower_iso isoMv_108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_78

def isoMv_113 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_113 : Lower dom_113 roots_113 goal_113 5 :=
  lower_iso isoMv_113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_78

namespace S_93
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (12, 28), (12, 76), (13, 29), (13, 77), (17, 81), (20, 28), (21, 29), (21, 85), (24, 28), (24, 88), (25, 29), (25, 89), (64, 72), (65, 73), (65, 81), (68, 76), (69, 77), (69, 85), (80, 81), (80, 88), (84, 85), (84, 92)]
def r1sG : List Nat := [8, 9, 12, 12, 13, 13, 17, 20, 21, 21, 24, 24, 25, 25, 64, 65, 65, 68, 69, 69, 80, 80, 84, 84]
def r2sG : List Nat := [72, 73, 28, 76, 29, 77, 81, 28, 29, 85, 28, 88, 29, 89, 72, 73, 81, 76, 77, 85, 81, 88, 85, 92]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [75922494528584, 23146741712924, 75956716587089]
def xsM : List Nat := roots_93.map (· &&& dom_93)
def goalM : Nat := goal_93 &&& dom_93
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdcc6ccf1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x333300000000000033330000cc00cc0000000000cc00cc030303030000000003030303088888888000000008888888b33333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 94 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03fc0003c3fce03bc0db372ffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf93fd4a6fdbfce17bc5db372ffea6b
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_93 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_93 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_93 == dom_93) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_93 goalM u ys) : RunD dom_93 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_93 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_93 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_93 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_93 roots_93 goal_93 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_93 goal_93 := by
    have h0 : isConstB dom_93 goal_93 = false := by decide +kernel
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

end S_93

theorem low_93 : Lower dom_93 roots_93 goal_93 6 := S_93.noCircuit

theorem low_115 : Lower dom_115 roots_115 goal_115 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c000c000c000c000c, 64, 66)] (by decide +kernel) (by decide +kernel) low_113

namespace S_124
def pairsG : List (Nat × Nat) := [(8, 72), (12, 28), (12, 44), (12, 76), (16, 48), (20, 28), (20, 52), (24, 28), (24, 56), (24, 88), (32, 48), (32, 96), (36, 44), (36, 52), (36, 100), (40, 44), (40, 56), (40, 104), (64, 72), (64, 96), (68, 76), (68, 100), (80, 88), (80, 112), (84, 92), (84, 116)]
def r1sG : List Nat := [8, 12, 12, 12, 16, 20, 20, 24, 24, 24, 32, 32, 36, 36, 36, 40, 40, 40, 64, 64, 68, 68, 80, 80, 84, 84]
def r2sG : List Nat := [72, 28, 44, 76, 48, 28, 52, 28, 56, 88, 48, 96, 44, 52, 100, 44, 56, 104, 72, 96, 76, 100, 88, 112, 92, 116]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [44083748543536, 44341849251912, 39635372224556, 39943603236960]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb2968124966cf63a6946ba64119737c0
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88888888000000008888888c04040404040404040404040404040400220022002200220022002200220023111111100000000111111110000000088880000888800008888000088880004400440044004400440044004400440200020002000200020002000200020011111111111111110000000000000000
  | 0, 1 => 0x1010101010101010101010101010101
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432805326705436505432105
  | 6, 0, 0 => 0x432605
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xff00fff30706eff1f1c003fc00f000fc003838f000003bfc0000
  | 0, 1 => 0xcf8f91
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5500aaf30f0eeaa1b142abfd54f049fc95793af44242bbfe4a09
  | 0, 1 => 0xcf0f11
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
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x965ff8fb93649d7e883076ed78caed350db77178
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xe
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def isoMv_121 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_121 : Lower dom_121 roots_121 goal_121 6 :=
  lower_iso isoMv_121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115

namespace S_125
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (12, 28), (12, 44), (12, 76), (13, 29), (13, 45), (13, 77), (16, 48), (17, 49), (17, 81), (20, 28), (20, 52), (21, 29), (21, 53), (21, 85), (24, 28), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (32, 48), (32, 96), (33, 49), (33, 97), (36, 44), (36, 52), (36, 100), (37, 45), (37, 53), (37, 101), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (64, 72), (64, 96), (65, 73), (65, 81), (65, 97), (68, 76), (68, 100), (69, 77), (69, 85), (69, 101), (80, 81), (80, 88), (80, 112), (84, 85), (84, 92), (84, 116)]
def r1sG : List Nat := [8, 9, 12, 12, 12, 13, 13, 13, 16, 17, 17, 20, 20, 21, 21, 21, 24, 24, 24, 25, 25, 25, 32, 32, 33, 33, 36, 36, 36, 37, 37, 37, 40, 40, 40, 41, 41, 41, 64, 64, 65, 65, 65, 68, 68, 69, 69, 69, 80, 80, 80, 84, 84, 84]
def r2sG : List Nat := [72, 73, 28, 44, 76, 29, 45, 77, 48, 49, 81, 28, 52, 29, 53, 85, 28, 56, 88, 29, 57, 89, 48, 96, 49, 97, 44, 52, 100, 45, 53, 101, 44, 56, 104, 45, 57, 105, 72, 96, 73, 81, 97, 76, 100, 77, 85, 101, 81, 88, 112, 85, 92, 116]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [27544316816412, 75922760556616, 39944359858480, 45136232591404, 92518248165472, 75956716587089, 26749410562376, 45187571915824, 76042616981600, 92415974262812, 40739175948332, 75957123690577, 71575987887176, 26440509501724, 76043019640904, 92535494553696, 27544316031048, 92656020238417, 92655550471249, 92449392052305, 23146202411036, 40738118971436, 13555271029064, 23146741712924, 44083765320752, 92449861814353, 92449794711633, 40772345601072, 23181349624880]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 16
  | 5 => 201
  | 6 => 853
  | 7 => 517
  | 8 => 43
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf6659147f5699f36f208f3e9ed51fb74c67b855c8f277d3585d1035e7e4571f063fd579f610783185197ae1c4ed59bab449fb19e3ded3521258853381ed46c1d
  | 5, 0 => 0x4d60e4c84d195c854c09e88c497d619c48715bec485fcaa3475fb603450d08ed44b76b054497946142829293410ff0d440b962b840b4f0974077d9ef40417b993f946aec3f6634063f14c1123e571bff3dac0eed387ac234369f4781365975c5363f747f33e941fc33bc2ae32e246ed52e1d83cb2dd97d622cea252e2c9c8b912b3528cd2a2e2571289d8e9728896d4c23364b2b2331b3342170e6e21df1b6d61d95ef8e16e720ab15d6f4cd159c6d911536ea4912e924fa116c58c90ea00ec20cef995c0cb5ad500c66827f0bebedb40afe84d90a57789e096e4ebe091b7b6a0840236203f26bb7033df9f0030ed8a402e2ee0b0238c9a0018066230137a229
  | 5, 1 => 0xaeeb5f40ad46adb7ac6b63d9ab831ec1a97004b3a8cc5652a8763d5fa848d97fa830c2f1a6f1dd43a564f9f3a0a3da5b9e0826f99d8165d79cdda0ee9c9ed6c99aaaabbb9a48944198aa585e9798782c9793d506972693d9969da197935c4c22926659958eff74578ea41f9a8af0580688a5b5788873737487c7e5f784a74b6f82f6d609829f530f814a59bf803a4b577fa5e0067d10fb1877ae22727799019b74b2a563724f26b46ff0b99b6f9f7f9e6db02a066baa793c695e3161682bb403670d91fe65671a2e65494d64641918dd607e163b603232065fe832c55e3bcff95c1152ec56424dfc554ff89955100f3a52681f14520133ca51a5d0e0504923fe
  | 5, 2 => 0xf75cd7c7f6525119f64da436f4a1dbb3f3dac765f386ba05f0f21291f05596e4ed18a46aec0d685bec0c69e1e4eec656e40dc272e3aa1538e38c0799e37f6e5de31bc20be16c489edfd70c7cdf81eac5dec89855dec02b24dceb10e9db22400eda0cb6c9d9ae50c4d90459b8d78868c8d6316a0ad60d7c93d5955e62d5548a30d52621b4d48c7ff2d3543d05d2e4c998d1b4cec7d1798f55cfb73cb2cdedf1d9cd1dd437cc3bb9c8caf7c02fca3a3eecc8d84139c78b491cc77c6957c689a820c2a255b9c2951246c0a02af1be1fa0d2badc3fc3babebbeab99a365fb923c4b0b89c1cf5b5d1fb4bb52552d9b4b11787b29651eab1ec8143b0425b7caf2eabae
  | 5, 3 => 0xff8f85b5ff2fb29efd6b4f74fc269cb4fba5d7eef98b22aff86f656af7ea9cfcf7daad49
  | 6, 0 => 0xf54addd0f14a15e0eef19570eedc5e20ec68a540eb7c08d0e6600860e3418a80e18f5460df105180de529dc0ddae1580c6243810c3fbd0b0c17e05d0c03291b0ba791b80b8c5ef20b89de6a0b722ae50b6408210afa19400aef22770acd5a730aca25850ac20b5e0a98061b0a89fabf0a6843220a00f4ac0991810c0989e61f08a53e3308930b1b083bd73807e4f44407cdf8c5079c1d45079355cc0759adef073739090718082c06e6f6ff06d8bcef06c1c47d05f6b07405eba7df053f65a605344336052a4f5005016eaa04a9f262046e297404463b0e03e0b7c6036e209402e392d402b733ec029cb696027447bf01906422013ef12e01170f7a0076a28e
  | 6, 1 => 0x1d0606d31cd818471cce3c521cc47ed71cbbe71d1cae539b1c9d9a9b1c4eb2151c12e9681c1167041bec2c021bebdadc1b9f7b961b9d74dc1b963fe41ac4f2881a6457f81a58fe731a554b521a3567fb192b3174186c7e181823fcb2181f2e0a17831f1b171d5fc516fce5c516fc02df16e89b5416c7717c16ab7084168ffde8168f0bb0167c87001672da86166c1481161aa18d15a80ca2156cea5f14dfc62a14de964a14c2652014875373147be5f11462e3cd14477ab41300e30212dc2df312cb708b12bf3b1412918818128c0c80127cb5991273541a11fbdd2811cfc87711c2be2811af851a10e112b21098c5b9101f531110184bed10168a190f73a39b
  | 6, 2 => 0x2f4e6ca02f270a9b2ec06d692eb575412e7f764f2e620c342e3d57102e1001832dc0b6b12dbe8e8f2d482e772d1060482ceaa5182c8c40182c8426982c6ef4622c1daf8d2bcc86952bba89a72b91fe202b192e342af294c92a6d3a272a14a252294c4fb1292f4a7028f74f3e27c8383127737d802666b2ef2625e7cb25d479432594f21a249ae8e024757265244c5920244a7aa4241e8610240fef1d2405a1912401afe423e5adff23d54b902381c3ca230fc90723061d7d22f4a5a522f34eb522ca3e5722930f79226f04ca2265f8602252807022513a7e2152cdb421433587206600151f65ab1e1eaa12bb1e6f6fc21e65967e1e3b83081d985ff01d303f21
  | 6, 3 => 0x418bd3d2412f3bb8407536f93efb8b073eba1b583e978a1d3e83725f3e39c7203e37dde63e0e222c3dbf05c13d4b15a13d2148fd3cfd73a93c4f2ddf3c336ba83bf046223bb1548d3b9ebb6b3b7ea44d3b3055f83ad6195d3ab3b6093a973bb739d8528e394f61d83914959338989a5c3821207d37f0ba8937d5bd163791dac037499f9b3747ee9d370998203702090a36b6848836a20a09363f747f36098380354d3f6c3541b074353bf15a352dce96352c159434caee4e3485c2153439e9ab33dc6fcd33b6d66a334161de331f2e7a331733673312b03132b04fe5323831b4323288be3221858f314071ee3100ea31309f185f30423de7303f5b822fc076e9
  | 6, 4 => 0x5738cf77570be45956fd3e7456d14160566147e15638bad755f9cc96559723e454ebfa39549089b153f31ae153e60dc15370993553265a2752c596d752c57e9b520f1c1551e8122351e731705181f66751469082511bc5df5116ed5f50ce4fb650a58ce15092578f4fefae404fd6c2f14f46c1044ef5177b4eb402ed4e8f94334e3f38da4e1cfd014e13bfe54dedc5e64d744abb4d28a6274ce59d764ccbc5564c7a6f934c180b504c09e88c4aff14ce4abb20694a9da3904a36b72148ac0ae44846879c47d3f06a47c3654147b0f3c9469c90df4696d99645ff9fa7457ac8be452c5f42451b2bb144ec1b794423ebe743aad68a4354e7f0432eb4c8428c7c12
  | 6, 5 => 0x6d9e85806d14d4cd6c33cb6a6bd8eed36baea7bd6b820e8d6aea57c06a5af30d69fac1f069a2438c6973538f691c0d5f6856adc8684a4c8a6793137866ffd51466f8df4f66cbc8366657efef65aa00156577d36965671a2e6555be73654d7c34651b52d064f9f30f64e5f83664a84f5f63f871b56390a19763599db262f0b3d762ce0a77620f7aa261d8d7b961c944b16144901061340c2860c227735f9933b75f8396c25f01b9675e1feaf45def3d755d5c3c765cd04c445c4f7a9b5c0382955bd7cfda5bc7d8e95b719aa55b127f735ae2ed605ad4887a5abf00985a0e5af359f9bebb59d8c4fb59cfc2b45940127f5911183958c7d1b35778fa3d575150ef
  | 6, 6 => 0x7de3a63f7dd3ffbc7d4ded177d4c96277d1bc06b7ce8ec067ca7fa0c7c8cfeef7c6c79ed7c2e03957be016927b973b527b6f67f67b4df4cc7ac5d3227ab47d0a7a7357917a6f53567a181a7679ff1d5679bef29079a089667992077279885db179576479792d3c8278beddf078be7099785eee2678534485781ca64077a731b477a4b697771cd26e76f26c9c76958bcb766c30da7621a74e75f6bc4e753639ae7448ee947422523873fc2b4373bd12d373a87c5073a4b7447361443573401a5d731b3ad7731587a77275d15972245e6571d31e0271cc56d871b247f5719e50b571158f5c7043ce876f83eb366f3f00f86f1eff096eb455066e333f776da38212
  | 6, 7 => 0x8f9af7e68f7998258f659d4c8f20f03f8e71f2ee8e4ec2b08dce86928d71a5c18d707ad98d3fe9f68c700fe18c2866a58c08262a8bfcb16b8be8b6928bc80af68bb6f8028b48a4468b3247178b0271558a3a547189f380b28951eb4f89086e2787b62d2e87a97dd887801628876c1b4f871ad09386d1a6f3869667b28687274685f13fbb85c4f8928562927685476f14854618248479dcee846bba2a83ba628b8390bd4f836741638338619681f89f5381f0013581b8748d818b896f8150e67680729042805615f8802de8c97fdf30207f60ea597f36a36c7f1985df7efe627d7efd0b8d7ed60a577ea5a0927e89a5ae7e65b2d77e0ea2b57df7bdbe7df03e4b
  | 6, 8 => 0xa5a99e79a4349e5ea3ac132ca39678baa35ae504a25839a2a247a4e1a21b6005a1ac1ae1a1974884a1848596a1361c1aa0ea5b40a090c6a9a02da8bfa0237f6b9ff02d879fde21b49fb58a8e9f8d0a869f85a6b49f4d6ada9ed4e4ef9ea1f74e9e7d33599e10740f9d9c6de09d952cbd9d2b0aaa9d23f1969d09e0d29cb977d39c07f15f9bf43ef69b8c32349ae4402a9a5dfda099b95b5199b298e49997fb3c9994546c995e19859858eab797dd50369761f7eb96da906e96b6b00e96a87551963d044f95c0b15a959baac09511433d94ce51ee9421e8a293f2f8a59308eda59273f4c7922b584f922697e59176c465914b6d4c907ca35c9029a52b8fb3228d
  | 6, 9 => 0xbb13a2edba854ed8ba691daeba32c7a3b9c7fe18b9c5dd61b9bf4d07b8722919b81092edb7bf8f0cb7820eb6b77b577db76d299bb709c7c5b687cb40b6206400b61817cbb5cae217b5c60b9fb5b8bb60b5b1ec2db58b7e0cb467a265b441e830b4086775b40724a0b33eb7f4b32015c8b31c42adb2e460f1b2d9644ab2868cbab27c1256b2579cbdb23945a6b106cc5cafc60d0faf9a35f1af8ebf07af3439aeaef98204aeeb5f40ae8e4943adca4164ad7cea03acff4ac7ab92606daacd81c3aabdbfc5aa7438eeaa0af022a9ecf39ca97e0793a90d4a5fa866eab1a800e036a7cd922da711fd26a7000007a6f1dd43a6e1ba63a6ab6123a6886633a5b637b5
  | 6, 10 => 0xce2bb842ce161dd0cdfdfeb6cd69f8a1cd5e261ccd500358cd3527aecd175a8bcc3ba325cc1f8d7dcb9dbe05cb45ab86cb0d397ccadd574bca1c2af3c9ed45e0c9b059a8c9ad3eeac93d46dec93adc12c8de74fac8db2e81c814c938c7fcc984c7f7f30cc7e2ababc7dc174cc7bb4aa5c77c6957c66ad8fdc6323645c6305830c61c9bd3c618256cc5d3775fc5a283b9c43d6e8ac397597fc33c1203c3364d6fc2c4b4d9c21e121cc1ce6754c1b3bcedc1819041c13dd822c1305873c104374bc0a77081c01a2ab1bfd11adbbf7109bcbedb09b2be41ed92be1ea36fbdd0080abdc46414bd7bbb92bd4e4ce8bc6f6a0fbc612462bbe43663bb40f12ebb207968
  | 6, 11 => 0xe2f1ce2fe2da4cf1e2bec5f5e2046554e202c54ae1fafc93e1e57e67e1c017f5e0f24ba7e0c95fd6e0564b0ae04fc6aee04a872ddfc01faadfb8b63adf9be00edf8281d5df4830c9deff3c32def08fa9def0839bdee75e8cdeb41ba4de7e15d9de25991dde043250ddc98f57dbe6fdb1db406044daf84c32da5233f0da017a96d951f4f4d936d192d8a50eb1d8976bbbd87fb930d86fbc47d7c69dadd7b1460dd7611a65d6df682bd6c80b49d5b723a8d54693c1d486cea4d46d7034d46677e9d3b6ba11d2d14884d2b78fefd2293bdad20d0ab0d1a44b61d12d2181d0e9da9ed0298e1ad016161bd013f2b5cfd9b023cfae741ccef83ffccedfdd6cce9ed5ed
  | 6, 12 => 0xf91e7b03f7dd89e4f65e9bcbf65a4f1ff61c830ef6137218f5e65afff553cfb5f5193966f50b043bf49bd009f3e5f168f38aeab3f3775276f36e0c17f35e1a10f356b641f2c544edf29c3934f2587331f20b46a0f124f906f0e0aa45f0affd46f09a9183f06ba186f0531c75f04e9ef1ef618493eec6bbadee9caae7ee5aef99eda9c2abeda247d9ed992ff8ed07160fecd635bbeca24e0cec68f63eec47cc66ec3ccac4ec336203ebde462debca3392eb982dc9eb649813ea92d407ea697643e935a6a7e8b67b49e8599a78e811e302e80bb407e7c0b4dae7b7dfb7e72a7698e6616d9ce6103f74e5827252e55cde64e3b33ab0e3af9566e384b2e1e36584c6
  | 6, 13 => 0xffdbdd50ffcb1765fee7cdfdfeccaa9bfe73a84cfe376397fe251cddfe19e575fd69e7d9fcf93047fc74a777fbe7de8cfae4fdf2fabec6eafaa712fefaa4f250fa95bb31fa5434cefa376926f9ba0647f9a85256
  | 7, 0 => 0x217648042151869e213f522f20f82a1420e0c8c41fe5d30e1fa76b981e355da81e01fff61d0bd9b11b72e91a1a3d0cf519f919f218e5e27e18ab0c991835ab3a1818d50e17d917ed17c4e74e17c15400171a6844164842351568abc814d0852813fcf8381344dcd812cda16312a49be6123dccb81215eea111b3c69210e5719d10381215102099030e3418a80d3a29250d2944ea0c33af110aa630da0a9a2e0e0a89ffb009ef057e08930b1b083e901807a5bda206a8ad420617522605e6eda105944d0f0567ecaf04d93f6a04b6b3e704958a0f0361139b033d17e6029385fc0250574a0217665501fb3f1b01ae734000a5407c0093cade005fa0ab00352aeb
  | 7, 1 => 0x400946a23e96aa093e73a5743d6fa10f3d3b11083cc3300e3c90e9173c7cb3ee3c5dacc63c5a03943c07932d3beb15943b7592d33b42634e3afe52303ab3b60939a8e24b38084f4435cafff135230ddc34e0e0f3345f24ad3312b0313308732532ddb055324f0310324367f83178ef1d312a586c304ef99b3033b5572f27c4da2e9917952ccffc602cc9a39a2cafd34f2ca26dcb2c9d045f2c6628232c2e18562c07dfb32bbc43882b192e342ad2b2142a4888e82a01843b28b1319c26f5d5a52686efc92666b2ef262edfa52622a1d12516073025084a6524d67a6324349659242801fc23f8f12723d79c1323938af5230fc90722cc9a6b2253daa82204f549
  | 7, 2 => 0x620cf5f06171a98760a9307c5fc134215f0c2edd5ee3a7ef5e11e71a5cc76fa45c3ee7c35be6e2555b719aa55b1004795ae2ed605a8e725d5a6d129c59d819a25948480c58f5e1b05867346b57d162cf57114b875707d9015666cad45588ceb1554b4173554b31525549ffc4539acc0d53725a685323d70652e3ad2352a23f32509c230a5062f4164fd7e0d24fc50ef64f975d444ef1d2ea4ee25a684eaa13d34e8437c64dd7aa994d622d034cb638f64ac919214a92bc6e4a819d574a77c03f49592d4e488d192b47303248470e2b1246cbb1dc4695ea46467d9528453bdfa044bcb20b449383bd446ca8414406d36a4375749242448c64418b1a75414804d0
  | 7, 3 => 0x7df7bdbe7db1419e7d6910797d47b0b87d33b5df7d2294597c5e3cbb7c1b733e7bfa46d37afdd608794b8b527929b8e9788a667c786b1840779ea36776ae1e17751ee19774b4c9717451403e73bf584e7330ab09731587a7731430b772d176897225d74b715ed5e2713036ec71158f5c70fd86ac70a424197099ceb26fc6b7e66fbb84b66f868d206f59a2026f1eff096eae58be6e8678806da02bb46d42e4ca6cfde3586cd7a97c6c7613506c48fc376c33cb6a6bbe56de6b16476a6ab0d4ae69da875b699571c5691c0d5f68d5913f683d6be967ce702467bab61e67ba8cf7668cf68366467a63663b838f659fbbe9653f5948632e0310628f42a76287f45a
  | 7, 4 => 0x9f80fd8e9ed4e4ef9ebd35459e38162b9d952cbd9d511b9f9cc79a979cb977d39c27200d9af6320b9af13b599acf3ecd99099847986f96369837d77297a5e6b5978e5d01974c202697080f08959baac095552ea0953079c49444cde992e247d19189ed91917a8e4990c906098f7a33748ee76d2d8e8bd9858e65d3418e582f7d8e2028ce8dc7ee218d3769988d36f7c78c700fe18bda89c48bd6bc658b650c2e8b6345508b457ec18b3181b289810c4c88d5f55288a6c137876613cf86f96cfb861f5a3685f13fbb85629276847b967e8457beb88338156982fe925782b3098382a78886820a32f081f0013581c1113880a566a47f1985df7e3fe0a37e0eb221
  | 7, 5 => 0xbbf9d0d5bbe43663bbd9c03abbb5bfb7bb48ab1fbae570a2ba478b82b9e7005eb9521accb8614c40b85a2725b7e4a98fb77b577db5cae217b5c523d7b5a18292b58465f7b4ff9e88b47d44dcb3e63dffb3951ddcb34f2922b2895d25b27087acb1657212afd3f2c7af7c1740af0065d7ae218885ade548a6add226e4adcba1daadaa8fd5ad569b61acb5e131ac714efbab927ca7aa2f3cf5a916c3b2a800e036a7c0dacea71b8175a6fa8b67a6f7c949a662f511a659bbc2a63c8972a5b10dd8a5a4b668a58da79fa4e90765a455e3d3a3ef6674a3933c6aa38004c0a34183a0a2bc62d0a2b2d65ba2a39e80a214f13ba0bf115ea0b63a23a040bc8d9fb20f48
  | 7, 6 => 0xdc493550dc29082cdb800338db14a7f9dae30b3adad52ea2da76c2d9da017a96d9ec177fd9bafe76d9ad4f37d8fad547d8895e7cd813e0e6d80a8910d7ca5fdad70367f5d61221bdd5a261cad429c7efd398b8aad31b503fd1e9be63d0bfe6c2d0245b7ecfc91526cf57856ecf2a72ebcf2665bfce189fc0cdd223a0cdb78296cd8e383dcc8fa5d9cc42d07ecc342d97cc2b24c8cc231cf8cb161296ca7d32f1c9ee85acc94ca1a2c8e16654c886fbbac82ad981c7dabe12c7cb7863c76995c2c730f0eec6960820c5cc7d0fc58935a8c53af5a2c4335effc3dc1636c3d50beec357be6ac34d68f1c3413f96c1e573dbbfc60c5cbdc46414bd5e05c1bc508952
  | 7, 7 => 0xfe68af25fdc8eb87fd9acb12fd618e0afcfce5f2fcbff6fbfc4a7965fbb3426ffbaf3a8ffa9a03fffa0dd59ef9c9c480f941849bf90db192f8e25a5ef8b2d756f8a99e07f88d0ae8f757feb2f67356c6f5fdf40cf4efec1bf44bb5abf36265a2f2cd2f47f23c4207f233fbf9f1a922a5f0987589f08c3c50f0619e8fefff03b6ee88ff96edfd2574ed51842eece4587feb8c67f9eb597a8ceae78709e89ef827e88cdf7de872f7aae863d3c4e81fc2a6e6ec9396e5b86cffe269e89ce2211ff3e1fafc93e1c103efe12c32a3e0d06799e07ac925e04a872de0040b0ddfff20cbdf793e45defce9f2de7e15d9de78e231de213508ddd5fee4dd147859dc872453
  | 7, 8 => 0xff8a0354ff6c283fff4b4078feaf2b45fead5b58
  | 8, 0 => 0xfe062aa8f476c5d5f36265a2f2c48082f0d71c25f0619e8fd61221bdcfc91526ce189fc0cdd223a0cccb0285c3e03a50bdf27411bcf88b7eab927ca7a916c3b2a3933c6a9b78a86890b8d5e98b6345508b1f343282fe92577f48a6dc73bf584e7330ab097225d74b68cbee9b66f7d17c62c57de85ee3a7ef5d899d495c5491135588ceb150560ced4962669d459f7b62328aca9e3012a4f72b929a8120e0c8c41a9e14f319fc30e913fcf838
  | 9, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccc88cc88cccccccc8888888b3333333330033003333333300000000cccc0000cccc0000cccc0000cccc00033333333333333333000300030003000cccccccccccc0000cccccccccccc000333333003300330033333000300030008888888888888888888888888888888b3333333333333330000000000000000
  | 0, 1 => 0xcccc0000cccc0000cccc0000cccf3333333332233220000000000000000cc00cc00cc00cc00c000c000c000c0022223333222233330000000000000000cccccccc00000000cccccccc000000030003000300030003000300030003000cccccccccc88cc0000000000000000000000000000000000333033303330333
  | 0, 2 => 0xcccccccccc00cc0000000000000000033330000332200003333000033220000cccccccc88888888cccccccc8888888b3333333333333333333333300000000cccccccccc00cc00c000c000c000c0000000000003300330000000033333333cccccccccccccccccccc0000cccc00033223300332233003322330033223300
  | 0, 3 => 0xc0c0c0c00c0c0c0cc0c0c0c00c0c0c0f3003300330033003300330033003300c888c888c888c8880000000000000002222000022220000222200002222000000cc00cc00cc00cc0ccc0ccc0ccc0ccf2223222322232223000300030003000cccc0000cc880000cccc0000c88800033333333222222223333333300000000
  | 0, 4 => 0xcccc000088880000cccc000088880003030303030300000303030303030000088888888888888888c8c8c8c8c8c8c8f3333333330033003333333333003300cc88cc88cc88cc88cc88cc88cc88cc880000000333333330000000033333333c0c0c0c0c000c000c0c0c0c0c000c0022222222222222222222202022222020
  | 0, 5 => 0x4444444444444444444444444444444732233003322330030203000302030008888000088880000cccc0000cccc000303030303030303030303030303030304444444444444444404040404040404303030303020302030303030302030200000000088888888000000008888888b3223300332233003222300032223000
  | 0, 6 => 0xccccccccc000c000c000c000c000c0033333000333330003000300030003000ccccccccccccccccc0c0c0c0c0c0c0c333333333333000033333333000000000000000000000000cccccccccccccccf3223322332233223000300030003000cccc0000c8c80000cccc0000c8c800030303030202020203030303020202020
  | 0, 7 => 0xcccccccccccccccccccc0000000000033330000322200003333000032220000cc88cc88cc88cc88c080c080c080c0800330033003300330033003300330033cccccccc88888888c8c8c8c88888888b2323232322232223030303030003000cccccccccccccccccc00cc00000000003030303030303030303030303030303
  | 0, 8 => 0x888888888888888800000000000000033330000000000003333000000000000ccccccccccccccccc080c080c080c0833223322332233220000000000000000cc88cc88cc88cc88c888c888c888c88b3333333000000003333303000000000cc00cc0000000000cc00cc00000000030303030303020203030303030302020
  | 0, 9 => 0xc044c044c044c044c044c044c044c0473223020332230203020302030203020cc00cc00cc00cc0000000000000000033333333332233223333333333223322c0c0c0c0c0c0c0c00c0c0c0c0c0c0c0f3000033330000333300003333000033cccc0000cccc0000cccc0000c0c000033333333333300003000300030000000
  | 0, 10 => 0x440044004400440c4c0c4c0c4c0c4c0110011001100110111011101110111000000004444444400000000444444473333333332233223333333332223222cccccc00cccccc00ccccc000ccccc0033220000332200003322000033220000cccccccc0000000000000000cccccccf3333333333300003030303030300000
  | 0, 11 => 0xccccccccc000c000ccccccccc000c0022222222222222220303030303030303cccccccccc00cc00ccccccccc000c0000110011001100110011001100110011ccccccccc888c888c000c000c000c0030203020302030203020302030203020cccc0000cccc00000000cccc0000cccf3333333222200003333333322220000
  | 0, 12 => 0xcc88cc88cc88cc00cc88cc88cc88cc033332222222222223333222222222222c000c000cc00cc00c000c000c000c0022222200222222002222220022222200cccccc00cc88cc00cccccc00cc88cc022222222222222222020202020202020cc00cc00cc00cc0000cc00cc00cc00cf3223322332233223320332033203320
  | 0, 13 => 0x8888880088888800888880008888800333333332222222230303030202020200ccc0ccc0ccc0ccc0ccc0ccc0ccc0cce2222222222222222222222220202020888888888888000088888888888800033333030222220203333303022222020c0c00000c0c00000c0c00000c0c000031113111311131113000300030003000
  | 0, 14 => 0xcc00cc00cc00cc00cc00c000c000c0033333333000000003030303000000000cccccc00cc00cc00c0c0c000c000c0033333300333333003333330033333300444400004444000044440000444400033330000000033333333000000003333ccccc000ccccc000ccccc000ccccc0033223320332233203322332033223320
  | 0, 15 => 0x8888cccc8888cccc8888cccc8888cccf2223222322232223020302030203020ccccc000c000c000ccccc000c000c0023222322232223220300030003000300cccccccccc880000cccccccccc8800033223322332233223300330033003300888888888888888888808880888088833333333322200003333333332220000
  | 1, 0 => 0x4440444044404440ccc0ccc0ccc0ccf3330000333300003030000030300000cc880000cc880000c8880000c88800033223322222222223300330000000000888880808888808088888080888880830303030303030303000300030003000cccccccc88888888cccccccc808080833333333332233003333333333223300
  | 1, 1 => 0xcc00cc00cc000000cc00cc00ce2222222222222223333333333333333cccccccc88888888888888888888888b03003033030030330300303303003034444cccc4444cccc0000cccc0000cccf3333333332233223030303030203020cc00cc0000cc00cccc00cc0000cc00cc0110033001100330011003300110033
  | 1, 2 => 0xcc88cc8888888888cc88cc888888888b3333333333333333030303030300000c0c0c000c0c0c000c0c0c000c0c0c0033333030303030303333303030303030044404440444044404440444044404473333300330033003333330033003300ccccccccccccccccccccccccc0c0c0c00000000000000000303030303030303
  | 1, 3 => 0x8888888888888888c8c8c8c8c8c8c8cb2223222322232223222322232223222ccccc0c0ccccc0c0c0c0c0c0c0c0c0c22223322222233222222332222223322c0c0c0c000000000c0c0c0c0000000000000000030303030000000003030303444444444444444444004400440044000220022002200220022002200220022
  | 1, 4 => 0xcc00cc00cc00cc00cc0ccc0ccc0ccc0f3333333333333330303030303030303ccccccccc8c8c8c8ccccccccc8c8c8cb3113311331133113300330033003300cc88c080cc88c080cc88c080cc88c0833222222332222223322222233222222cc00cc00cc00cc00c800c800c800c8033333333330033003300330033003300
  | 1, 5 => 0xccc8ccc8ccc8ccc8c0c0c0c0c0c0c0c33333333303030303333333330303030cccccccccc88cc88cccccccc000000033333333332233223322332233223322cccc0000cccc0000c0000000c00000033223300222200003322330022220000c080c000c080c000c080c000c080c0022222222222222222222222233333333
  | 1, 6 => 0xccccccccccccccccc8c8c8c8c8c8c8cb33330303333303033333030333330300000000000000000c0c0c0c0c0c0c0c000003030000030303030303030303030000000000cc00cc0000000000cc00cf3333322332233223333332233223322ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc00220022002200220000000000000000
  | 1, 7 => 0x4400440044004400cc00cc00cc00ce2222222222233332222222222223333cccccccc88888888000000000000000000000000000333300003333000033330000000000000000c000c000c000c00303330333033303330333033303330338c8c8c8c888888888c8c8c8c8888888b3333300333333003333000033330000
  | 1, 8 => 0xcccccccccccccccccc00cc00cc00cc00000000022222222000000000000000000000000000000000000cccccccccccf3333333222222223333000022220000888888888888888888880000888800011111111111111111111111100000000888888888888888888008800880088033333333333300003333000033330000
  | 1, 9 => 0xccccccccccccccccccc0ccc0ccc0ccc33000000330000003300000033000000000000cc000000cc000000cc000000cf03030303030303000000000000000000c000c000c000c000c000c000c000c033333333001100113333333300110011ccccccccccc0ccc0ccccccccccc0ccc33223322332233223322000033220000
  | 1, 10 => 0xcc00cc00cc44cc44cc00cc00cc44cc440330033002200220033003300220022c0c4c0c4c0c4c0c4c0c4c0c4c0c4c0c40330033003300330000000000000000cccccccc0000000000000000000000033333333303030303030303030303030cccccccc44444444cccccccc000000033330000333300000000000000000000
  | 1, 11 => 0xcc0ccc0ccc00cc00cc0ccc0ccc00cc033333333333322223333333333332222888888888888888888888888000000033333333323232323030303030303030c0c0c0c0c0c0c0c0c0ccc0ccc0ccc0cc033003300330033003000300030003000000000cc00cc0000000000cc00cc032323232222222223232323222222222
  | 1, 12 => 0x4444cccc000000004444cccf3333333330033003030303030003000c0ccc0c0c0ccc0c0c0ccc0c0c0ccc0c111110101111101011111010111110108888888888888888800080008000800323230302222000032323030222200000c0c0c0c0c0c0c0c0c000c000c000c022222222222222223333222233332222
  | 1, 13 => 0x4444444444444444444400004444000111111111111111100000000000000000c080c080c080c080c080c080c080c0b3333300333333003030300030303000000000cc000000cc0000cccc0000ccce2222222332233222222222233223322cc44cc00cc44cc00cc44cc00cc44cc033333333111100003333333311110000
  | 1, 14 => 0x8888cccc888888888888cccc888888880000000000000000000333300003333c0c0ccccc0c0ccccc0c0c0c0c0c0c0c22222323222223232222232322222323cc00cc00cc88cc88cc00cc00cc88cc8b33333333222322233333333322232228888888888888888cc88cc88cc88cc8b0303030303033333030303030303333
  | 1, 15 => 0xc888c000c888c000c888c000c888c0030203020302030203000300030003000888888cc888888cc888888cc888888cf3333333333300000000000000000000ccccccccccccccccccccc0c0c0c0c0c32323232222222223030303000000000000000000000000000cc00cc00cc00cc0000000003300330033003300330033
  | 2, 0 => 0x888880008888800088888000888880033303330333033303030303030303030ccccccccccccccccc0c0c0c0c000c0033333333332233223300330033003300004400444444444400440044444444470303030300030003000300030003000ccccccccccccccccc0c0c000c0c0c0003030303030003000303030303000300
  | 2, 1 => 0xc0c0c0c0ccccccccc0c0c0c0c0c0c0c22332233222222222233223322222222cccccccccccccccc0c000c000c000c033333333333333333333303033333030000000000000cccc000000000000ccce222333322223333222222222222222288888888888888888888cccc8888cccc0000000030303030303030303030303
  | 2, 2 => 0xcc88cc88cc88cc8888888888888888880000303000003030000030300000303cccccccc88888888cc00cc00880088030303033303030333030303330303033cccccc00cccccc00cc00cc00cc00cc022222222222222222233223322332233444444004444440044444400444444033333333333333333322332233223322
  | 2, 3 => 0xcccccccccccccccccccccccc8888888b3332222333322223333222233332222cc88cc8800000000cc88cc88000000000000000111111110000000033333333040404044444444404040404444444473223322332200003322332233220000cccccccccc888888cccccccccc88888b3333322333333223333332233333322
  | 2, 4 => 0xcccccccccccccccccc000000cc0000000000303030303030000030303030303cc00cc00cc00cc00cc00c000cc00c0033333300222222003333330022222200c8880000c8880000c8880000c88800011111111111100001111111111110000c0c0c000c000c000c0c0c000c000c0030333033303330333030303030303030
  | 2, 5 => 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c800000003322332200000000332233228888c8c88888c8c88888c8c88888c8cb3223322332233223322332200000000c0ccc0ccc0c0c0c0c0ccc0ccc0c0c0c333333333322332233333333330033000c0c0c000c0c0c000c0c0c000c0c0c022222222222222223333333322222222
  | 2, 6 => 0xc0c0c0c0c0c0c0c00000000000000033003300330033003300330030003000cccccccc00880088cccccccc0088008b0303030303330333030303030333033000000000000000000000000cccccccc00000000011001100000000001100110c0c0c0c0c0c00000c0c0c0c0c0c00033003300220022003300330022002200
  | 2, 7 => 0xcccccccccccccccccccc8888cccc88880003030000030300000303000003030ccccccccccccccccc0c00000c0c000001010101010101010101010101010101cccccccccccccccc888888888888888b3333333333333333333330033333300ccccc0c0ccccc0c0cccc0000cccc00033323332333233323332333233323332
  | 2, 8 => 0xcccc0000cccc00033333030333300003333303033330000cccccccccccccc00cccccccccccccc000003333000000000000333300000000ccccc8c8ccccc8c8ccccc8c8ccccc8cb33333333030303033333333000000000000000000000000cc00cc00cc00cc033333330333333303333333033333330
  | 2, 9 => 0xcccc000000000000cccc0003333333333000000333333333300000000cc000000cc000000cc000000cc0000303030300000000030303030000000000000000cccccccc00000000000000033333333333333333333333333003300ccccccccc0c00000ccccccccc0c000000003300000033000000330000003300
  | 2, 10 => 0xcccc0000cccc0000000000000003333333333333333303030300000000000cc00cc0000000000cc00cc00000003333333333333030333333333333303000000000c0c0c0c000000000c0c0c0c333333333333333333333333333300000c0c00000c0c00000c0c00000c0c00033333300333300003333330033330000
  | 2, 11 => 0x3333333300000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x581434174058641a00403010020f40c01414174058581a0040a8180a0440a0142601402810021240584420044058341e0c4058141a0e4058141a0c405814140940301402084038180a0440180802004
  | 5, 0, 0 => 0xb43c2c110014000b02834560050002c0a1e150394000b118341e0050002c0a0d148014000b028a01a0050002c4e1e130014000b028344a005000901616050014000511834440050002c0a10108014000b0283440005000143c1f008014000b02878081d50002c0a1c0d801400150301414005
  | 5, 0, 1 => 0x2c0a1e1d00140024028e46a0150002c0a1e1c03940014028786e0150002c221e1b0054000b0f0d41e0c50005468110f0b14003305814200a50002c1a2f078014000b028c81a0050002c621e1800140005068bc44005000141a22148014000b028785c00501860221e160018000b1687814005
  | 5, 0, 2 => 0x2c0a2f0d8014000506888004750000c8c0d008014000b028788a445000cc160521835400420283402005000900a41160394000b13878800050002c0a10050014000b028fc1a015000cc2a0b028354000b0289c1a0050002c221e020714000b1f078140050002c0a3d1e0014000b028ec1a005
  | 5, 0, 3 => 0x5416050213540033058143c3d5000541605068014280b088141a0160002c200a0780140018058141a0050002c1a0f0011d4004c058141a0050002c0a1e0092d4000b028401a0050002c942c00801400240a014080150002c920d00801416050f1200200600014200a110014000b028b0780e5
  | 5, 0, 4 => 0x2c0a0d2b0014000b028787a0050002c0a0d2a80140006050041e005001501605068014000521834440050594c220d0080180015058341e0050002c0a5206801400150283444005000143c2c00945400460f140020050002c0a1e278014000b028789c0050002c0a1e108394000b088141a475
  | 5, 0, 5 => 0x143c2c110394000b02878bc0050002c2c1e150014001505814360050002c2c1e160394ba0b02834380060002c0a0d2e0014000b0f0f41e0050002c0a1e2d8014000b0b078b40050002c3c2c00965400050f0f4440050016028110f0b14000b02878ae0050002c0a1b0011d4000b218341e005
  | 5, 0, 6 => 0x2cc6050500140033058b43c385000141a62110014000703014140050002c0a2c009854000b028282e475000cc160d0083d4002405814140e50002c0a60068014000b0286878005000cc0a0d008894000b0f0b01e0e50002c2c1e1a8014000b028f41a0052f82c0a10050018000b02878140e5
  | 5, 0, 7 => 0x2c1a010780141611028101a0160002cd41e34801400240b104580050002c0405008014000b02878d00050002c0a67050014000502004444d50002ccc050680140005068044400500014ca01110014000b069881e0050002c0a040085d4000b0b07870005000181605020054000b02834c8005
  | 5, 0, 8 => 0x2c0a620d8014000b0284c02005059c4221e020058000b029c0140050002c0a0d378014000b029b81a0050002c0a10368014000d0083c44005000cc16050086d4000b02834d80050002c2c2c1e0014000b02834d60050002c5a1e1c00140033058b4583c50002c08010793540033058143c1a5
  | 5, 0, 9 => 0x3d82c0a1e050018000b029e81a005000500a0a0085d4000b02834f2005000143c1a110014f00b02878140060002c0a3f3b805400490f1d802005000903005050014000b029d4020050002ce852050014000b168b0780050002c0a0d39801400720f0b0020050002c0a1e0d0014000b0b07842005
  | 5, 0, 10 => 0x2c021b078014003305814460d5000000c05020050000b068701e005002001605050014000b02834fe0050002c0a1e3f001400050086c440050000cfa1e008014000b0f0681e0050002c0a1e3e0014000506870440050009016050d0014000b08840140050002c0a100200140033058583c2c5
  | 5, 0, 11 => 0x15122c0080140033058b43c0a50002c0a0a440014003316878582250002c0a1e190014000b028790e0050002c1a7f07801400050500424005001083c86008014000b02a141a005000900a84160014ba0b02834004760002c0a0d418014000b02841040050020416050680140058058141a005
  | 5, 0, 12 => 0xb0f23002005000cc161e1622d4000b02878b40e50002c0a01041354060b08834020060002c2c1e050014000b02879140050002c0a1e02111400160f0b044005
  | 6, 0, 0 => 0x5416050f0b01cc00058144e1e1c0018000b0288c3c900030001605160051e00600238660b0f0b01ec00028b05e3c1100180005160f04429003000160516234780060002c921e1a80400c000002c5a1e16001400240c0143c2c0030002a0b02878da006000143c35110008ec00019183c35008018000b02a181a0100300016742907858006
  | 6, 0, 1 => 0x2d2e1e1603c00c001982c0a230f0b18000b028792c01003000160529078b40060002c0a1e4a8008ec0005814f41e050018000b02878080023b000660b4a0143c0160013016050f0d400c00058143c2c498018000b4901402380030002a0b02878540060002c0a100f0d400c0005814142f1e001800053d0785822003001220b0283402006
  | 6, 0, 2 => 0xa02c22050f0d402e0005844201e160018003305814583c23b00016050f0845e006000001605068bc00a000287936014d0018000b028fc3c011c300016050f0b1320060002c0a351e26000c001985416050f0e1800050f0283822003000300b028786a0060009016053d0b000c0005814ec0d0080180007058143c2c003000161e1a83c00476
  | 6, 0, 3 => 0x2c0aa20f0d400c001202c0a0a0e001800050f09802220030000c0b02828020060002c0aa11a80400c00058143c0d0e0018000b0288d402c0030002a0b028786a006000cc16051a80478c00058143c38001118000b3d078580f003000660b028793e2c60002c0a1e4f0d400c00058b05e3c0780180015058143c9d003000161e162701e006
  | 6, 0, 4 => 0xcc0a230f0b044c0005814201e548018000b0f028380f0030001605118788a0060002c0a1e162a000c00058440a1e1a91d8000b02a9c580100300016050f028fe0060002c0a1e0e29800c00058143c2c0d0018001e160701e220030014a0b0287860006000143c2c3f88800c000581414010005d8000b02a903c2c00300016055187858006
  | 6, 0, 5 => 0x16016050f02800c000581558a0160018008e058143c0a0030000a1e1c088004760000c8c1e008e000c00058143c820011d800050f0b1062200302c0a1e022ac02007001600a1e1608800c00470143c2c1100180014058443c2c0e3000660b0288c3c0a60002c0a1e12a4000c004002c0a1e160018000b02878149300300016055507858006
  | 6, 0, 6 => 0x2c0a35068008ec00028280222001358000b590143c2c0030004805208b000476000cc16055882802c000a8143c35110018000b02878863500300016051a988780060002c0a2c0687000c00058143c0a418018000b028b078005830001605118795e0060002c3c260083c00c00570793601078018000b028785e900030015a0b0287858006
  | 6, 0, 7 => 0x2e03c2c0088800c002c02c3c2c078018000b0289c583c0030004805208d40200600238161e1603c00c00058143c26358018000b028793c0400300016055b834020060013016050f0e000c001982d6c1e3480580033028796a0111300016050f005680060002cd4050f0b000c0005814201e1c00180005208b002b3003000660b11878580f6
  | 6, 0, 8 => 0x2c3c2c00af000c00058147e2c008f180033058143cbb00b000661505814583c60002c1401078009ac000f0b0fe0f11001800055d004782200300016050f2e47000600054161e1a83c00c000c02c0a1e1c00180015058143c950030002a0b02878080060002c3c38078008ec0005814a41e1a8018000b02878340a00300c16050f0b000447
  | 6, 0, 9 => 0x2c0a2c1e00088c00058143c2c610018003302878582f11300016050f304700060002c0a9d008f000c0005b003c0a008018003302878582214b00016050f0b17e0060002c3c0a3f83c00c001982c3cb50083d8000b0287858be00300016050f168b80060005416050f0e000c0005844a41e16001800330581402381e300016050f0e000bd6
  | 6, 0, 10 => 0x2c0a1e0530c00c00058143c2c44001800050f0b0440063300016050f0b002c5600014461e1608800c0005815881e16001800050f0b18622003000982402904580060002d74011e03c00c000a82c0a0d008018000b02ab03c2c003000161611878580060002c0a1e1a95400c00058146a011e00180033058143c0a17b0000a1e1600424006
  | 6, 0, 11 => 0x143c350088998c001a02c221e1600580033058143c0165b00c16110f028020070032816050f0b000c000a02c0a0d008018060b0287808010038000a2c1e088004760002c0a1e4130400c000191858011e00180015028787022003001920b02828020060002c0ac80f0b000c0002b1c58011113580015058143c82003000660b0f0b05e0f6
  | 6, 0, 12 => 0x2c0a1e160ac00c002602c0a2c1e0018000b02840583c003000160521834020060002c0a520f0e000c000588c3c2c078018167108878140100382ce2050f010020070182c0a1e160017ae00058159e0d0080180015058146a0d00300016ce160059a006000146a011e08800c00058143c2c1280180033058143c5a00b0001605050f000476
  | 6, 0, 13 => 0xcc16050f2e802c00058786a0107b318001805814583c0030000a230f02844006000540c050f0b000c000581408011e0018000005814200a002800162c1e03c004760002c0a1e1307000c000a82c3c38078018000b02878420023b000000b0283400475002b80a1e4d87000c0005844461e163418000b638b0020f26b0000a1e5a80444006
  | 6, 0, 14 => 0x2c0a2c608f000c0002ac41401110018000b02834020f003000480b0288c140060002c0a431a83400c001982c0a1e009b58001505814583c0030001605160f000bd60002c0a1e1a97000c0005814583c6b0018000b02879aa5c0030001635008f01e0060002c0a0a00801a8c000a0143c0a00b4d8000b0288c3cd2003001a20b0287858006
  | 6, 0, 15 => 0x2c0a3500b6800c000282802226c8018000b02879200023b00016230f0281e006000cc1692028b002c005b078d201110018000b02879b035003000281e160041ed360185416050f02800e00058143c0a1480180024058583c2c003000461e1603c440060002c0ad70f0b000c001982c0a270f0b18000b028787055003000161e5a8041e006
  | 6, 1, 0 => 0x143c0a110a400c00058143c0a468018003305b800a1e16300016055d07078006000541605050f000c0005815be011c001800de0589c3c2c0030000a011c0f0440060002c0a1e6e8e000c002602c0a1e1080180015028b0782200300016110f070700060002d620a0083c00c000a82c0a1e6e0018000b02879b60100300016050f0f402006
  | 6, 1, 1 => 0xcc0a1e160888ec0005878588d078018000b02879c42c003000660323078580160002c02381e03c00c001202c0a0a1780180015058b0780f00300016050f0345e0060017416050680400c000a82c0a1e10801800000a82c0a0d0028015c0b02834020060002c0a52160f000c00058143c351e8018000b0287802e10030000a1e050bc44006
  | 6, 1, 2 => 0x3a016050f0b000c5f058143c0a0e001c000003014140100280016050f0b1ce006000143c016588800c00058143ce6008018000b02b94023c00300066050f0d4022260002c3c0a1783c00c00058143c2c7200180033058143c0a23b00016050f0bd4c0060002c0a1e0538c00c000f0b05e0f110018000b02878705c0030003c2c0788852006
  | 6, 1, 3 => 0xcc300b0287858c001982c0a1e4a8058000b028d4383c003000660b02878080160002c0a1e7600400c001982c3c2c0791d8000005814860d0028001605160345e0060002c3c2c00bac00c0005814c01e1a8018000b028b07855003000664c058143c2c6000cc16050807858c000287858ea110018000b02ba43c2c0030000a1e2d00444006
  | 6, 1, 4 => 0xc16050680400c0005844581c1e00180033058143c011c300016050f0b1de006000cc2a0b0287858c00028786a62110018000b0f168020f00300016050f0e000ee60002c0a230f3b400c000581420c716001800050f2e80222003000161e00b2c1e006000cc16050f27858c001982c3c350083d8003305814583c4c30002a0b0287920006
  | 6, 1, 5 => 0x2c3c353103c00c0005815620a0e0018002405814026d003000161e5d0041e0060002c0aa0008e000c00058144e1e050018b00b02878580a003801e40b0287858006000144e1e1608800c001982c0af10f0b18000b02879aa0100300016050f3c002006000143c013688800c000581458dd1e00180015058c43c2c003000660b02a883c2c6
  | 6, 1, 6 => 0x2c0a3f0f02802c001985416050f0298000b028b0785c00300066050f004702260002c0a1e310e000c000002c0a1e1e8014000b0f004da0f00300016050f0dc02006000cc2a050f0b044c001982c0a1e4f02980033058143c8200b000167d02878020060002c0a0d0088800c00058143c2c7a0018000579878582200300016920282802006
  | 6, 1, 7 => 0x2c3c2c7b83c00c0019854161e1603d8004c058143c2c00300016050e0e0780060002c3c2c0e3d800c007902c0a1e050018003305814a41e1630001666028786a0060002c0a1e0500088c001982c0a35068058003312014822c00b0000a1e1a804440060002c3cf50083c00c00028785822001118000b3a3386a010030000a1e4e80444006
  | 6, 1, 8 => 0x13016160f0b000c001982c0a2c008f1800050f028440023b00006460f028020060002c0a1e2800400c00058143c2c6b0018000b028b07800773000061802878580060002c3c350083c00c0005878580f001118000b02805203c00300016050f254c80060002c0a1e0200400c001982c0a230f2d58000b028780290663000660b0f004700f6
  | 6, 1, 9 => 0x2c0a1e0e32c00c001982c0a2d0f0b18002405814140023b00016050f03400476001300a1e1608800c000581458017c9358000508078582200300016c011878580060002c0a1e050003ac001982c0a1e1615580033058143c9f5ab000160516005f00060002c0a350698800c00058143c641c0018000b028784c2f0030015c050f26c5e006
  | 6, 1, 10 => 0x901605080b000c0005878140f0011d80015058583c2c0030000a2c1e26044006000600a1e1608800c00058143ca60011d800050f254022200300016050f0b1f4006000143c040088800c00058440a1e161118001e1603c440023b000000b02878580e5058147e1e0500400e00058141401598018004c058143c0a00300016050807814006
  | 6, 1, 11 => 0x2c0a1e163f400c001202c0a040080180033028b0023c1130000a1e1608800bd60002c0a2c310f000c00058143c35370018000b4a014461e003050161102878140170002d6c050680400c00058158e1e1611180015059d19c2c0030000a1e4f0b0440060006016050f02800c000f0d4020f11001816050f09802007e380016fb028fc3c016
  | 6, 1, 12 => 0x2c0a101602800c00058143c0a608018000b02879741c00300016050f3fc580060002c0a2c068008ec00059980a1e1c00180015058143c0a003000660b02828023c60002c0a1e050017ac0005814f41e7f001800050f0b182220030000aa20f0b04400600130161e1603c00c001202c0a9500801800050f004702200300016100f0b01e006
  | 6, 1, 13 => 0x2c3c011c03c00c0005815742f1e0018001505878580f003000660b16004780f60002c3c2c078017ac001982c0a1e10805800001982c0a0d00a80016050f070da0060002c3c9e1603c00c000581446351e0018000b028780300003000162c1e2601e0060002c0a350680400c000c02c3c2c078018000b0f254020f003000161e020041e006
  | 6, 1, 14 => 0x2c0a1e358e000c000581458641e00180033058143cd816300016050f0d4e60060002c22050f01002c00058154102008018001502878142200300028051187858d360000c16270f0b000c00058443c011c341800050f27814220030000a1e41004440060005416110f0b1a0c00260901605050018000b0287a0201003000660b02878585c6
  | 6, 1, 15 => 0x543c2c0788800c00058793c0a078018000b0f208020f003000160529078140060000016050698800a5f059c40a1e00801c00240a82c0a0a0030002a0b028781a00600014a41e1608800c001982c0a230f1698000b0287858550030000a350680444006000cc16050f07070c001202c0a9e050018002405815040100300016050f3fc14006
  | 6, 2, 0 => 0x5416051603400c0005816081e160018000516004782200300016051a8bc780060002c0a1e1b00400c00058d41a010780180024208b0020f0030002a340287858006002440a1e3b00400c0005814080d008018000b02878590300300016054b8786a00600054161e0503c00c000a82c0a1e530018001e008e01e22003000660b0287802906
  | 6, 2, 1 => 0xc02c22050f0b000e0005878590a078018000b02878590900300016050f006100060002c0a1e420b000c00058143c6248001800050f0d438220030000c1e160041e0060002c3c2c0780018c00058143c0a838018000b0287814550030002a0b0287a0c0060002c0a1e8280400c00059980a2c1e0018000b029e83c350030000a1e16088aa006
  | 6, 2, 2 => 0x2c0a1e4a87000c00058143c731c0018000b02878081c0030001605118787a006000143c2c6e88800c000584458011e3418000b02878585c003000161e1603caa006000443c2c0e08800c000002c0a040093540624058141401003800162c008f01e0060002c0a1e130008ec0023078580185801800ae02879360023b000000b0283402005
  | 6, 2, 3 => 0x16016050f0d400c00058143c01868018003305814581c1e3000660b0288c3c3560002c0a2c358f000c0005815a4011e0018000b860790c010030011c33058143c3860002c3c350e03c00c24059c40a0a00801c000505004782200300016050f029ba0060002c0a1e1a9fc00c0012014722c008018000b08878141c0030001605588285e006
  | 6, 2, 4 => 0x2c0a1e0517000c002c02c221e160018000b02c403c2c2230001605178e0780060002c14011e03c00c0002878585c11001800050f43c022200300016050f00520006000b0023c0788800c00019183c2600801800050f0840222003000000506804440050002c0a2c870f000c00059d00a0d008018000b028b002da003001020b028786a006
  | 6, 2, 5 => 0x143c2c4c08800c0012014822c0e001800050f0052022003000161e161701e00600014461e2d08800c00058143c2c1e8018000b02ae8780023b000161e16005ecd060002c3c210083c00c000002c1a0107801400050f070702200300016050f208380060002d6492028b000c00058154e35008018000b029e83c3800300016050f0b222006
  | 6, 2, 6 => 0x2c0a1e05001dcc00198143c2c008898000b02878fe3800300016050f0bd960060002c3cd81603c00c00058143c4500801800050f0b04400773000660b3a338580160002d2405118b000c000a82c0a1e130018000b0288e262c003000481402828020060002c3c353f83c00c0005814461e160398000b02878591200300016051a83438006
  | 6, 2, 7 => 0x2c0a1e418e000c002c02c0a1e1c0018008e058143c38003000161e00a401e0060002c0a230f27400c5f058143c0a0011dc008e1982c0a2c1e3000660b0288c3c3860002c0a3f1187858c000588c3c5a078018000b028b0e63c003000660b02878140160002c0a1e8a00400c001982ccc050f0b18000b0f070700f00300016051a80436006
  | 6, 2, 8 => 0x2f82c0a1e0200400e000594c0a0d00801800050f0b0c4220030002a0b02828004d60002c0a351e0008ec00058143cba17801800050f0b22e2200300c16110f0d402007000cc161e160041ec0005878d2018b0018000b02a80140100300016050f454580060002c3c2c07801dcc0005814461e1a8018060b08878580023b800160511879aa006
  | 6, 2, 9 => 0x14461e1a88800c000587859170780180033058143c0d00b06016050f0b0140070002ce8053d0b000c0005a80580107801800032308c3c2c00300016053d0b0780060002c0b1a0f0b000c000a82d701e160018000b028785e6d00300066050f028022260002c0a1e0518800c008c82c0a1e160018000b8c1483c2c0030006615058143cb56
  | 6, 2, 10 => 0x2c0a460680400c001982c3c0a0083d8007b058143c2c00300016110283402006000cc16050f0054cc001202c0a1e160398000b600780238003000661e160041e2260002c3c7f1c03c00c0005814141c1e0018000b02878591c00300016050f0b2360060000016050f06800a000a82c0aba1e0018000516070782200300066240581414016
  | 6, 2, 11 => 0x2c581c1e03c00c000588c3c3507801800050f0b0c8220030001605161fc780060002c0a1e1087000c000002c0a0d0e0014000b0287802080030000e0602878580060002c0ac70680400c0005814461e020018000b8f0141a0100300016050f0d44a0060002c0a0d00a4000c00260163a1e1600180033058143c2f1c300016055882800476
  | 6, 2, 12 => 0x2c0a381e0008ec0005a480b21008018000b028b1063c003000b00b028b078006002381605160f000c000a82c0ac7161358000b02c80023c003000000b02804360050002cc6050f0b000c001982c0a23160f18000b02879863800300016050f034c40060002c0a1e0519000c008f82c0a1e162f58000b028786a2b003000660b028b01a016
  | 6, 2, 13 => 0x5416050f2d400c001982c0ab5008f18000b028b01a6200300016050f071200060002c0a1e1c8d402c0005c900a1e16001800050f0d45e22003000660b0287858736000143c35110a400c0005814460d0080180074670b002220030002a0b028d4780060002c0a1e9182800c00058143c2c910018161102878580400b8002a0b028786acc6
  | 6, 2, 14 => 0x2c0a1e658008ec002c0500a1e160018000b0287803290030001605118d41a006000ce500b0287858c00058143d271a8058000b028780326003000480b0282802006000cc16054b87858c00058143c95178018000b02878082f00300028050f00470d360002ccc050f02800c000288c3c38110018000b02c946a010030000a1e0500444006
  | 6, 2, 15 => 0x2c461e1c03c00c000581656011e0018000b02878b40022300016050f0e052006000443c2c00889a0c00058781401078018000b02878586e003000660b028b05e3c60005416050f10000c000a82c0ab1050018161102878080a00b802540b02878580060007858010788800c00058786a2f078018000b600b0023c003000162c3f8f01e006
  | 6, 3, 0 => 0x2c0a1e164b800c0012014140111001800050f0340222003000660b02878141c60002c0a1e5d0008ec00058143c0a358018000b028b1863c00300016940280478006000cc0a1e1607044c0002878586b110018000b0f0b25a0f003000160596078580060002c221e05005a0c000a82d6c1e348018000b7d8143c01003000660b029e83c2c6
  | 6, 3, 1 => 0x2e18050680400c000002c2c1e1600140033058143c2c3fb000161e690041e0060009016050680400c00028785e381100180033058143c2600b00066ae0287936016000143c38110a400c000f028020f110018000b02879042f00300016050f234700060002c0a1e368008ec000287802a6110018001505814703c0030000033058b43c2c5
  | 6, 3, 2 => 0x5016050f0b17ac000287a0c011100180005118b078220030006658058143c2c60002d24051a80400c00028b01a01110018004c058143c5a003000480b050041e0060002c0a35068bc00c0012014822c178018000b0f034020f0030001605138786a0060005016050f01002c00058143c3b1a8018000b0287808e3003000660b0f0b0380f6
  | 6, 3, 3 => 0x2c580d0083c00c000a82c0a1e2d00180015058143ccb00300016050f006620060002c0aa700a4000c00058147e1e1a805800330a82c0a1e1ab00016740288c140060002c22270f0b000c002602c0b30160018000b0f0bc700f003000660b0287870476000500a2c008f1a6c00058165e0d00801800050f0b0452e003000161e00a981e006
  | 6, 3, 4 => 0x13016050f0b01cc00470cc16050f0298000b0287802a64830026a0b028b0780060002c0a1e00bb400c00470cc0a1e160898000b02878147300300016050f4d0020060002c3d060083c00c0002878580199b4d80042028786a010030001623160f01e0060002c0a1e164c800c00028785873110018000005814460d0028001605160f052006
  | 6, 3, 5 => 0x980b0287854006000cc161e161fc1ec000a82c0a1e5d001800330581574011e300016059b0d402006
  | 7, 0, 0 => 0x2d8e1e160041e0070005016050f0047000700054280b02878580070000016050f09802006000015c050f26c020060005416050f0b0600070002c0b3811878580070002c221e160041e007000cc16050f4bc58017000901605638b0020070002c0ab10f0d402007000cc16050f0b0140170002c0a1e008e0013770002d6c0511878580070000016050f028380060005416050f00470007
  | 7, 0, 1 => 0x2c461e160041e00700000160505004004d6000002a0b028786a0060002e72050f0b002007002b816050f0d4020070000016050f0e00047600000b00b0287858006002b816050f0b000477000011c0b02878580060002c0a230f0280200700000660b0288c3c2c600014461e1600444007002b816b6028780200700000161e160701e0060002c0a230f0d4580070000016050f0b0fe006
  | 7, 0, 2 => 0x161e161fc1e0060005416051600478007000cc16050f104580170002c0a1e1a8b05e0070000016055d0047800600054160558878580070017c16050f0b0020070002e18050f0b0020070009016050f0b002007000cc16050f0b0d20170000016b80f0b0020060002c0a1e008e01e0070002d6c050f0b05e0070005416050f0b01e00700000660b028796a0160002c0a2c008f000d07
  | 7, 0, 3 => 0x2b82a0b02878580070017c16050f028020070002c0b100f0b0020070002c22050f0b03800700000160511878580060009016050f028020070000016940287802006000900a1e16004440070000c16050f0d40200700050160516004780070000c16050f0b00047700000660b02878582f6000cc160511878580070005416050f0b0aa0070002c0a1e008e000d370000016c00f0b002006
  | 7, 0, 4 => 0x2c0a1e97828020070000016051a8047800600090161e160041e0070002c0a1e1a804440070000016050f0d402cc60002c0a1e690b002007000143d2f1600444007000143c2c05004440070002c0a1e16006660070002c0ac70f0b038007000001605160f0004760002c0a1e1608800477000002a0b02878700060000c16110f0b002007000001605638b0024d6002b816050f00470007
  | 7, 0, 5 => 0x5416050f0b2760070002c3d2f160041e00700000160511878140060002c0a1e160062c0070002e74050f0b0020070002c0a1e160bc700070024416050f0b0020070002c3c2c050041e0070000028050f0b002d360002c0a1e670d402007000000a230f0b0440060002ce80511878580070002c0a2c008f01e0070000016050f2d40200600090160516028020070005016050f0b1ba007
  | 7, 0, 6 => 0x2b816051600478007000cc2a0b0287858017000143c2c34804440070002c0a2c008f000d470002c3c2c0083e7c0070000016b60f1a4020060000016230f0b01e0060002c0a1e164f4020070000c16050f004700070000c2a0b02878580070002c0a1e160059a00700000160558828020060047c16050f0b0020070002c0a2c008f000d370002c0a1e16006780070002c0a1e9d80470007
  | 7, 0, 7 => 0x5416050f338580070002d6c050f0d4020070000016050f0285e0060005416050f4c058007000cc280b0287858017000000a1e160bc440060002c0a238e878580070002ce8050f0b05e007000000a1e16088520060002e7e050f0b0020070002d6c050f0b0004770000016050f0b11a0060002c0a1e160bc78007000001605008e0780060002c0a1e008e044007000002a0b028b078006
  | 7, 0, 8 => 0x13016050f0b0020070000016050f168020060002c0a1e16005f20070000016050f005960060002c0a2c9d8047800700000660b028786a016058440a1e1602802008000cc16050f0b13601700000161e160bc1e0060009016050f0b0380070001816050f0b00200700000660b02878584760002c0a1e5b8b0020070002c3c41160041e0070002c0a1e1a8b0004770037816050f0b002007
  | 7, 0, 9 => 0x16050f0d4c40060002c0a236387858007000143c2c00888004d70002e3c0511878580070000016050f2e8020060002e80050f0b0020070002c0a1e1c8b002007000cc160558878580170002c0a1e4f0b0020070002c0a4611878580070002c220511878580070002c22050f0b1860070005416050f0b000cc70002c0a1e16028380070000c16051600478007000cc16050f0b0020f7
  | 7, 0, 10 => 0x2c0acf0f0b0020070002c0a1e1a804700070005416050f0d4580070002c3c2c0083c004d7002942a0b0287858007000001692028b0020060002c0a1e160e0004770005016050f0b0020070002c0a1e0500400d0700000160513878580060002c0a1e938b002007000143c2c0088800d070002d6c050f004700070000016050f004da0060005416b602878580070002c0a2c008f044007
  | 7, 0, 11 => 0x2c0ac70f0b05e0070005016050f028020070002c0a1e208b038007000500a1e16004440070002c22050f0b05e0070000016050f0d4020060000016050f0b0004460000016050f274020060005416050f02802007000cc16050f0b16a01700000660b02878023860000016051f87858016000006615058143c2c6000540a1e16004440070002c0a1e4f02802007000cd5c0b0287858017
  | 7, 0, 12 => 0x2d28050f0b0020070002c0a1e16004aa007000000a1e1a804440060002ce8050f0d4020070000016050f028004760002c0a1e1a8047800700050161e160041e0070002e86050f0b002007000000a1e16088004760002ce8050f0b0004770000006460f0b0020060050816050f0b0020070002c0a1e160f000477000cc16050f504580170032416050f0b00200700054161e160041e007
  | 7, 0, 13 => 0x2c3c2c4d8041e00700000300b02878580060000016050f254020060000016050f010020060002c0a1e050041e00700000161e1603c004760002ce8110f0b0020070005416050f0b070007000143c2c0083c44007000cc16050f004700070002c0a3f0f0b002007000cc2a0b028785800700000980b028785800600000160508078580060002d6c051600478007000cc060b0287858017
  | 7, 0, 14 => 0x2c3c2c0083e880070002c0a1e0500400d3700000160551078580060000016050f00470006000002a0b028785800600000660b028b0023c60000016050f0b000bd6000cc16050f0b002227002b816050f0b0020070000016050f2785800600015621e160044400700000161e1a8041e006000901605118785800700050161102878580170002c0a351600478007000001605160f130006
  | 7, 0, 15 => 0xa1e008e0440060002ce8050f00470007000002a050f0b0440060000016050f278140060000016050f208020060005416740287858007002b80a1e16004440070005416050f0b0780070002c0a1e16004b80070002c3c2c0083c00d370002ce8050f254020070002d621e160041e0070002c0a1e1600534007000cc16050f338580170002c0a230f4bc58007000143c2c00889b2007
  | 7, 1, 0 => 0x5016050f0b03800700000161e008e01e006000002a0b0f0b01e006000cc16051600478007002b8161e160041e00700000160529078580060000c16050f0b0020070002c0a230f168020070009016050f0b05e0070a02c22050f0b0020080000016051a83402006000004805208b0020060002c0a1e6c0b002007000002a0b02878140060002c0b101187858007002b816050f02802007
  | 7, 1, 1 => 0x2c0a1e1626c380070002e3c050f0d4020070002c0a1e1a805200070000c0a1e16004440070000016050f0b0aa0060002c0a460f0d4020070002c0ac70f0b0004770002c22050f0d4020070000016051600478006000cc16b602878580170002c0a1e054ec02007000143c2c9d804440070002c22050f0b0004770002c0a1e160285e007000000c050f0b0020060002ce2050f0b002007
  | 7, 1, 2 => 0x2c0ab10f0b03800700000160505004780060002c0a1e0500444007000000a2c008f0440060002ce80516004780070000c161e160041e0070000016110f0b0380060002ce2050f028020070002e8c050f0b0020070002c3c2c9d8041e007000cc16050f0d4580170000016050f0d4380060000c16050f028020070002e30050f0b0020070002c0ac70f0d4020070051416050f0b002007
  | 7, 1, 3 => 0x2d70050f0b0020070000016050f0b0b80060002c0a1e208b05e0070002c3c2c0083e9000700000162c008f01e0060002c3c2c0083c440070000016050f0840200600000000b0283402005000cc1605a3878580170000c16050f0b0d6007000143cce16004440070002c0a1e1a8b0c40070002c0a230f0d4020070002d24050f0b0020070002c0a230f0b0004470002c0b130f0b002007
  | 7, 1, 4 => 0xcc16050f0b00238700000160511878b40060002d80050f0b0020070000016050f070700060002c0ac70f0b1820070002d6c050f0b0020070000016050f360580060002c0ac70f00470007002b816050f0b03800700054160563878580070002e3c050f0047000700054171e0287858007000d016050f0b0020070002c0a460f004700070002c22050f004700070005416110287858007
  | 7, 1, 5 => 0x2c3c2c0083c00cc700054160511878580070002c0ac70f208020070009016050f0b00047700000660b02878580160000016050f0b000ee60002c0a1e1a8b0020070000016050f005200060029416050f0b0020070052816050f0b0020070002c0a1e4e8b0020070052416050f0b0020070002c0a230f0b000d0700130160511878580070002c0b380f0b002007000143c2c0088800cc7
  | 7, 1, 6 => 0xcc167402878580170002c0a1e1a82802007000cc16050f0b0023c70000016050f0b22e0060000c16050f0b038007000143c35160044400700050160511878580070002c0a1e1602800477000001605500b0020060002e18050f0d4020070002d6c050f028020070009016050f0d402007000143c2c00888014b70002c0a230f004700070002c0a1e1600566007002d80a1e1600444007
  | 7, 1, 7 => 0x16051607078006000001605118786a0060002c0a2c008f29a0070002c0a1e16070440070002c3c35160041e0070002c0ac716004780070002e3c0516004780070002c0a1e16006160070002c0a1e16010020070002c0a1e008e2980070002c0a4616004780070002c2205160047800700000660b02878140160000066050f0b0022260002d6c1e160041e0070002c0a1e978d402007
  | 7, 1, 8 => 0xcc0a1e16004440070002c0a1e1a9a4020070002c0a230f0b000d370002c0a2316004780070002c0a1e02028020070005016050f0b05e0070009016050f004700070000c16050f098020070002c0a1e1a83402007000902a0b02878580070002c0a1e1aa18020070053816050f0b0020070002c0a230f0b01e00700000660b0f0b0020f60002c0a23290785800700130480b0287858007
  | 7, 1, 9 => 0x16050f0d45e006000001674670b0020060002ea0050f0b0020070002c0a1e1626c5e0070002c0a1e1a9d8020070002c0a3516034020070002c0a1e208d4020070002c0a1e97804700070005416050f4bc580070005416050f0b014007000cc16050f028020070002c0a1e208b000477000143c2c008e044007000143c2c0088a9e0070002c0a1e16005ec0070024416050f0d402007
  | 7, 1, 10 => 0x143c2c008f04400700000161e160041e0060002c0ab10f0b05e0070002d6c050f0b0380070002c0a970f0b0020070189016050f0b0020080002c0a1e008e2a200700000160511878700060002c3c2c008e01e0070000016050f028020060000016660287858006000cc161e160041e007002b816051187858007000000a1e16004440060002ce8050f0b0020070002ce8050f0b0c8007
  | 7, 1, 11 => 0x2c0a230f0b27600700000660b02878581c60009016051600478007000cc160563878580170005416050f0b0d20070000016050f34802006000cc171e0287858017000000a1e05004440060054816050f0b0020070002ce8050f028020070002c0a1e1a8b0380070002c0a230f0b0b8007000cc16052307858017000cc16110287858017001d00a1e16004440070000016110f0b002d06
  | 7, 1, 12 => 0x161e050041e00600054160513878580070000016050f0054c006002b816050f0b05e0070047c2a0b0287858007000003c2c0083c440060002ce81e160041e0070000c160511878580070002c0a2c008f2aa0070002c3c2c008f01e00700000480b02828020060002c0a1e5b8d4020070000016050f034020060055016050f0b002007000143c2c0088aa6007000901674028b002007
  | 7, 1, 13 => 0x2c0a1e16070700070005016050f0b0004770002c3c2c0083c015770009016050f084020070002e300511878580070005416050f0d4020070002d6c050f0b1060070009028050f0b0020070000016050f418020060002c0a1e1655802007000001605118b0780060002c0a230f0b0440070000016051603402006000cc160511878580170000016050f0bc700060002c0b2f1600478007
  | 7, 1, 14 => 0x1302a0b02878580070002c0a1e1aa6c020070000016050f0d4004760000016054b878580060002c0a1e1626c004770005416050f0b0004d70002c0acf0f0d4020070002c0ac70f0b0020070002c0aa00f0b002007000011c33058143c2c60002c0a1e16005200070000c16050f0b05e007003782a0b02878580070005016050f0d4020070002c22050f0b0020070000016050f0b0e6006
  | 7, 1, 15 => 0x2ce8050f0b0380070002c0a1e1a8041e007000158e1e16004440070002c0a1e1607078007004780a1e16004440070002c0a460f028020070002c22050f028020070000016053d07858006000cc480b0287858017000440a1e1600444007000001605160bc780060002c0a1e160bc440070002c0a1e008e000d070182c0a1e1600400fc8000cc175802878580170005416050f0b000d07
  | 7, 2, 0 => 0x5416050f0b000bd70002c0ab10f0b0004770002c0ac70f02802007000000a1e16070440060002e3c050f02802007
  | 8, 0, 0 => 0x5815621e1600400e0b02878580107801c000b028786a0100302c0a1e1626c020070002c0a1e160008ec14058143c2c00801c2a0b02878580100382c0a1e1600400d07058143c2c008009ae00058143c2c17801816050f104580100382c0a1e161a4020070002c0a230f0b000c0b0287a5e2c00801c16050f0b0140100389016050f0b002007
  | 8, 0, 1 => 0x2c0a1e1600400c0b0287858011c001c660b028785801003800660b0287858016058143c351600400e0b5b0143c2c00801c16050f0b0020066382c0a1e670b0020070002c0a2c008f000c0b02878580111001c060b02878580100382c0a1e164ec020070002c0a1e008e000c000a82c0a1e1600195c0b02878580100382c0a1e1600400d37
  | 8, 0, 2 => 0xb0288c3c2c00801c000b02878581c00302c0ac70f0b00200705c780a1e1600400e0b029183c2c00801c1611028785801003800161e160041e0060002c0a1e0500400c00028785801110018167402878580100382c0a1e1600478007
  | 9, 0, 0 => 0x16050f0b002006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 67
  | 9 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x39cffffe39b880003fffc00000fc000000fffc03fffc0000000fcfc00fffffffc0000000000000fc039ce38ce39b8bfffc000000000
  | 0, 1 => 0x3ffffff0003fc0e70000000000000000000003f00ffc0000000000000ffff00000000000000000fc000000000000000003fffffff03
  | 0, 2 => 0x3fe600039cffffe39b8bfffffffc00000000000000003f3fffc0003fffffffff0000fffc000003f003fe6ff
  | 0, 3 => 0x1c1f03f0fc1c0c0003f003f00ff039c0000000000000000038e600fffffffffffc0c0e700000000fc00000000e398000e73fffc00000
  | 0, 4 => 0xe3980380000fc00f800039cff8fff9f8c0003fffff00ff039cff8cff9bfffffc0003fffff000003f00003f00e700e038e6e0
  | 0, 5 => 0xfc631c731c6474000000000e0fc00000000fffc038f800fc00f8fcfc6300700060700e000fc00e0fc039c0000e39b88000000038e6fc
  | 0, 6 => 0x3f3f0000000000fcffff03f003e3f3f003fffc000000000fffffffffc0e700000000fce0000000e3f8000e000fc00e0e0
  | 0, 7 => 0xffff0000000000000000038e600039c03800383f3fffc0ffc0ff00039ce3fce39b880e700fc0000fcfffffc00000000707ff03ff0703
  | 0, 8 => 0x39c00000000000000000000000ffff03800383f00e70000000000039ce38ce39bf800000fc0000000000fc000000038e000fc00f8e0
  | 0, 9 => 0xfc6300730067f00e000e000e0fc000000000000000e73fffffe6ffe3e0fc0ffc1c0c0ffc0ffff0000fc00000003e003f000000000000
  | 0, 10 => 0xfc63fc7ffc7c0ff18c71cc71901fc6300001c64740e73ffff8e6fefc000000fffff000000003fe60000000000fffffff0000fc00f800
  | 0, 11 => 0xffff0003f00e73f03ff07030000ffff0003f3f18c01cc01900039c00000003f00e000e000e0fcfc00ffff0003fc0003ffff8e600
  | 0, 12 => 0xff8cff9bfc0e738e338e6e2000000000003f0000380038e6e20000fc00ff9bfc0e700e000e0e0000003ff03fc000e73fe03fe0ff
  | 0, 13 => 0xe39b800e700fc00e0e0fffffffffffc0c0e738e300e0e00000e38ce398000e000fc38e6e0e000000003e003f18c0000000fc
  | 0, 14 => 0x3f000000fc000000000000000003f3f003f003ffffffc0000001c64000ffc0000000fffc000000fffff00e03fe03fe6ff
  | 0, 15 => 0x3ffffffe39bfc0e700e000e0fc000000000003f00e73f003f00030000ffffff98000e73f003f00ff039ce380e383880003ffff8e600
  | 1, 0 => 0xfc63fffffffc0ff00000000f80000000000e398000e73f0000000003800380e39b838f800000000fc039cffff0383800003fffffe6ff
  | 1, 1 => 0xffff03ff03fc000e73fffffffff039ce38ce39b8b807ff03c0f803ffffffff0003fc0e700fc00e0fcfffffc0003fc03fffc0ffc01900
  | 1, 2 => 0x39cff8ce39b8bfffc0fc00f800e000000003e3f38f800fc00f8fcfc631c731c64040003f003f00ffffffffff03e3f00003f03ff0703
  | 1, 3 => 0x39ce3fce3fbf80e738e338e6feffe003f003e3f00e73fe338e6ff000003f0000000707c0003f0703fc631c001c00740e700e300e600
  | 1, 4 => 0xfc0ffc1ffffffff03ff0703e3fcffffe3fbfbf18ff003f00ff03800380ff9bf00e738e33fe6e20000e000e003f80003f003f00ff
  | 1, 5 => 0xe3fc03f003e3f38f83fffc0f8fc039cffff0000000e73fe33fe6fffc0000000000000003f0038e600000000000383f00e738e33fffff
  | 1, 6 => 0xffffe3fce3fbfbff800fc3ffffc000003f003e3f0007ff03ff0703ffff000003fc000e73fe33fe6ffe3e0fff0ffe3fc0e70000000000
  | 1, 7 => 0xfc6303ff03fc000fff8e338e6ff039c00000000000ffffffc000ff000000000003f3fffc0ffc0fffc039cff8fe39b8bf0000003fff00
  | 1, 8 => 0xfffffc00fc03fc0e700000000000000fffffffffc0e7000038e600039c0000e39803f18c71cc00000039ce000e0038bf0000003fff00
  | 1, 9 => 0xfffffff0ffe3fc00000003f000003ff03ff0000038f800000000000000fc00fc000ff18ffffc01900e3e0ffffffe3fc0e700003fe600
  | 1, 10 => 0xfc63fc00fc67fc0e700ffc0e600ffe303f303e7f3fffc000000000000000000000038f800fc00f8fcfc63ffff000003f000000000000
  | 1, 11 => 0xfc0ffc03fffe73fffffffe2039ce38c0000038ff00fc00f8fce3e003ff03fff3fffc0fc00f80000000000fc03fc0e738ff38e6e2
  | 1, 12 => 0xffff00001c67fc00000fc0000fcffe003f003fff3f18001c07191c039c000000038000000fc38e6001c1ffc00fc000c0e738e33fffe2
  | 1, 13 => 0xfc6300001c6403f18c000000000001cfc0cfc180ff00000000f8fc03ffffff0003fc0e738e33fe6fffc00fc00fc67fff003fffc71900
  | 1, 14 => 0x39cffffe39b880003fffc000ffe3ff03f003e3f00e7ffe3f8e6e3039cfc00ff9bfc0e73ffff8e6fe039cff8cff9bff8ffc0fc00f8ff
  | 1, 15 => 0xe39bf00e000000000fc03ffe3ffe39b8bf000000000000ffff03f003e3f00e700fc000000000003ff03fc03fffc0ffc0ff00
  | 2, 0 => 0xe39b838f800fc00f8fcffff03f00003f00e73f003f00fffc6300731c647400000000000fcffff000003e3f00003f03ff0003
  | 2, 1 => 0xffff03f003e3f00e738fff8e6e2fffffc00fc000ffffc0fc3ffffc03ff00000003fc0fff8e338e6e2039cffffe39bfc707ff03ff0703
  | 2, 2 => 0x39ce38ce39b88007ff03c00003039cfc00e0038b8ffc0ffc0f8fcfc00fc00fc03fc0e738fff8ffe2fc001c001c6477fffffe33fe6ff
  | 2, 3 => 0xffffffffe39b8bfe738e33fffe20000ff8c000003f18c0003ffffffc631c031c64740003fe33fe600039cffffff9b8bfe73fe33fffff
  | 2, 4 => 0xffff0000fc0000707ff03ff070300000000fc03f00003f0038e6e200000000e39803f00071cc71900000000000003f3fffc0fc00f8fc
  | 2, 5 => 0xe3fce3fce3fbf80e700003fe6ff03fce3fce39bf80e73fe3000000e3e003ff03e3f00e73fffff00ff1c00fc00fc1c0c0e73ffff8e6e2
  | 2, 6 => 0x1c1f00000000000003f000000fc039cffff039803fffc0fc00fffc00000000fffffff18c0000019001c00fc0ffc1c000003f003800e2
  | 2, 7 => 0xffffe38cffff880f800fc0000fcffff000003e000700c700c70101ffffe38ce39b8bfffff003fffffffe00000fffc038ff3fff3ffeff
  | 2, 8 => 0xfffc03f0000fc3fff00fc00fffffffffc0003fffc00000fffce3fcfffffb8f83fffc000000000fc00fc03ffff83ffc3fffff
  | 2, 9 => 0xfc000000fffc000003fffff0000fc00000003fc000003f03c00000ffff0000000003fffffffff00ffe000ffff03e0000003f000000ff
  | 2, 10 => 0x3ff0000000003fffc0fc000000000003ff000003ff83ffffffffce3e0000003e3f3fffffffffff001c000000fc1c03f003f003fff00
  | 2, 11 => 0x3fffc00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffbdfef6bdfffff653dbfd084925fffc93fffedb6adacffff5afffffffdb36297f6d7f7bff279ce38ce39b8bfffe492a48493
  | 0, 1 => 0x2f7b6da00036ffffe492a4849348a5b490b4a3fc9ffe492a084939252ffff494d2102809240928fcffff924a92124c0001249525300
  | 0, 2 => 0xdaf7924a90024ff4212497fff24b7deffffebdfabffffffff6d7dbdaf7b6dab4a3fc942000009ac24ffffdb6ffffeddb6b7f653feeff
  | 0, 3 => 0x8e4d27f091512d2297f243f28ff67bc8208821248942104138e620b75a4b6f4b5c019ef29a629acfefd084925fffc92df7bffff2d7ca
  | 0, 4 => 0xb5084925ebdc838d009fc09f86c279ceb8deb9f8b6bdffffff7bff6fbdff9cffbbfdb6b40002dacb7c2e027f025e3f09e738e338e6e2
  | 0, 5 => 0xd8631c731c6475b6b6d642decff25084925effc938f809fc09f8fcd86314721460778f809fc09f8fc258c0000a29289b6b7d653deeff
  | 0, 6 => 0xd2f2b6da24a3f3f6a09242dacfcffffb7fab7f3fffd6bffff6d74800006db56dedb1bef6da62dacfff5084925effc928f009fc08f0e8
  | 0, 7 => 0xffffdb6fdb5e4fd4212497bff246fbdb798b7b3fedd680dbc0d700b7def7fee3dbab9ff29fe29fcfefffffedada136c707f603f60703
  | 0, 8 => 0x279c820882120a4001249525300ffffb7dab7b3fdbef64822484936fbdf79cf7bbfe494bfffd253480000fc904801238f009fc09f8ec
  | 0, 9 => 0xd0e224f324e7f1bea09e42decfc48a5900090024ffffffffffffffe3e04a454a0e412949292bf2824fd084925fffc93fd6adb6adac6c
  | 0, 10 => 0x90424867484c024108218c2110048210000142057ffffffffffffffdadfdb5fffffdb4212413fee249252924a24a093fd6adfeadfc6c
  | 0, 11 => 0xd2f2ffff6deff09e73283728782daf7fffffdeffe4108018c01100f7feb6daa6b3f98e809e409e8fcfd082490921122dd6bffffaf768
  | 0, 12 => 0x6fbdff9cffbbfede73aeb7af7e248a52490b4a3fc963386138e6e2fdadfdb5fffffc9e728e228e4e248a59125914e4dbef7fe63fecff
  | 0, 13 => 0x258ce184e39b8adf7adfea8f4eabf5fdb6fdb5c0c9e738e338e6e22718e38ce39982df21bfd7af7e8e100012027e093638cd348d28fd
  | 0, 14 => 0x48a5fc90fca3fe494adfe805048d8a5b5b0b5e3fff6b7f6d7fffffd80008211c64124295249525393fda86db5fffff1beb7fe53feeff
  | 0, 15 => 0x27fff7dee39bed9ef29e629ecfed0a06db56deff0be77682368483ff5afffffffdb1bef7fa63facff279ce388e3938bdd6bffffbff6c
  | 1, 0 => 0x98435967594c07f4200482dfc246d084104f7b8909e73fa63284ca27886384e39b838f809b409a8fcb7deffffebdfabfffffffffffff
  | 1, 1 => 0x275a024a0210009e73bef7bffeeb7def3cee39b8b845e44a89f827daf7b6da10036ffffedfeadfcff2508fc904a1122494809ac01100
  | 1, 2 => 0x279cff9ceb9babfffedfeadfcffe1a025b027e3f3cf81bfd5bfbfc984318631844076297f6d7f7bfffffffffffffffc0001201520300
  | 1, 3 => 0x279ce7bce7fbb99ef39e739eefeffe827f0b7f3f09ef7de738e6fb824027f00141203034000240403d8631c521c20749c600c300c600
  | 1, 4 => 0x48a5fc95fcafffffff693f68793f7feffffeffffb639ff34bf28ff6fa86f94ffbbf1be73ae33feee648a5f490f4a3ff6bdffb6bf28ff
  | 1, 5 => 0xeffdb7f8b7f3ffcfcbfffdbfbfcffffffffdb5f6fffffff7bfeefffd080000b6b0909423f653ae66861a0259027a3f09e738e339eee6
  | 1, 6 => 0xfffff7fef7fbffffa1bfd7ffffc000025b025e1b0005f603d2030325080000021003fef7fef7fffffebe5fff0ffe3fc9c60082008400
  | 1, 7 => 0x90420167014c009ef78e338e6f3b7de924a82120802949240000db0000249024a1b3dfe89ffc9fffc379efb8feb9f8bf6b76497fffb7
  | 1, 8 => 0xfffffedafeb3fc96300002084820000249024a1b2df7b6dbfaf7a2279cc30ce39a8b618c71cc61119279ce288e2938bfd6b6dbffff24
  | 1, 9 => 0xfffffffafff3fd20012003f28240252024a0000038f800900080900805d800d8000e494bfffd25348fbf7ffffffeffdbef76c33feeb7
  | 1, 10 => 0x48a5fc90fca3fedd680dbc0d700f3e227f327e7f2dd680928084009252924a000003cfcadfe89f8fcda73ffff594d67f420000248400
  | 1, 11 => 0x58b7fc9ffcafffff7bfffffffee279ce38cc31b0bdffadfea9fcfee3e027f527eff2dd680da80d40048a50000b4a2de9f739ff38f6ea
  | 1, 12 => 0x48a5000014225f6bdedfead78fff7e827f527fff3618031c47191c279ca288a2938a9d219fd38f6681c1fd80ad8100c9e73aeb7bffe6
  | 1, 13 => 0xd86318631c6457618c4108400110c1dd80cd8180ff6b6d6c2dfcff025226da000121bef78e33deef7d8a5fcb1fce7ff694bfffd75b4c
  | 1, 14 => 0x27def7dee39ba80000924000048e3f7b7fa27e3fc9e7fce3b8e6e36dadfc90feb3ffdffbffffbfffe279cef9cefbbbb8f949fc09f8ff
  | 1, 15 => 0x65a86594e7bbf18e809a409a8fc27dee3cee39b8bfd6a492a48400fffffffffffffe9f729fe20d4ca00000125014c00942004940d700
  | 2, 0 => 0x25886184e39b83af96dfc2df8ffffffb7fab7f3fffffffb6bfacffd86300631464570b809b40928fcffffb7fab7f3fc605f603f60303
  | 2, 1 => 0xefed27f0b7f3fedf7b8fbf8f7e2ffffda4ada124ffffffffffffff00a5000000024c9fffcf3b8e6f3279ce79ce39ba83035201760703
  | 2, 2 => 0x6fbdf38cf39bcc005e402800003b7defedaea93ab8fc89fe89f8fcfdadfc90feb3fc9e738eb78f7e2d8211c311c6477ffffff7bfeeff
  | 2, 3 => 0xfffffffffbdfeffe73aeb7fffe60210ff9c49092120840000d2835582318031c2455bc63fe73fee6cffdeffffffffbbfef7fef7fffff
  | 2, 4 => 0xffffda4afeb2dc307e402a4040348a5fc90fca3fed633f6d7af7ea65084104e7b893610871cc7190cc0a025b025e3f3dfe89fe89fcfc
  | 2, 5 => 0xe7fce7fce7fbf9b6b40002dacb727fce7dce39be9bef7fe736c6dbf3f227ff27eff3fffffffffffff1c0dd805d81c0c9e73bef7af7ea
  | 2, 6 => 0x1c1f900a90100d2297f243f28ffb75affff4b5d239fa09fc09fcfc0000000024a09000000000000001c1ad80fd81c000213f243a20ea
  | 2, 7 => 0xfffffbefffffdc0b809b40000d8ffff936ab7f2dc600c600c60101fffff3cef39bcffffffffffffffffe84b65fffed3bff7fff3ffeff
  | 2, 8 => 0x49256dec93fd21bfd7fff6cfffffffffffffc094adb6800048fffceffdfffffbcfcbfffd2d3d800006c906ca1b3ffb7ffd7fffff
  | 2, 9 => 0x6d080000b6b093694bfffff7b6cb5080125035c00404b603d203006dad000092124fffffffffffffff352ffff6fedb00296d240000db
  | 2, 10 => 0x2f7924a00024ffffedfea4d4db9252036f014c03ffebffffffffc61a0000026a2d3fffffffffffff1c084805d81c03f423f6d7fff6c
  | 2, 11 => 0x1b6d525348
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 345 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 345 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 345 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 345 then wireAt i else 0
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
  | 3 => 1
  | 4 => 11
  | 5 => 114
  | 6 => 764
  | 7 => 476
  | 8 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x385b4d56
  | 4, 0 => 0xefb51900dfd70c7ca9f35419a3a41a695f54b85a595d77d955df4d7e55672f4d4e819cca106d980106c567b9
  | 5, 0 => 0x89a6b019846bba2a83087a78827dbcf580c9e68a7fdd941e7c5942437a1e93fd78be7099762435456f80ed5f6e267ec76d1e0b6c6643a85b61964d8e571ab98055f9cc9655e0343b51e73170510af990508ac02e506dcd8a4d4678a54d2a7dc14bed6e3a4b8f0fa14a381365497d0a29496e54de453cec0a3c444a183ad0d2f43aa85bdc3a311005399973c73887728936eb249d3684cad235f30315352dce962dea69122c7daca42a9c6a5f2533fb5f22d0ddd3227e6a2d21f0a28c1d8e1fed1ce010ed1cbd2e701c3723b11b87a7f51b487c0d177d70471655891413c1de3810ffcbc70cbb045d0b64082107d3ed3404ff238904e11d3602b733ec0190808d
  | 5, 1 => 0xff65cd02fb110283f9ba0647f90e123af4216109f3164a78f13d1b53f060fa8bf01834e2eda247d9ed0f0eeaecfddb22ea697643ea5b8833d9aa95e6d7c83c91d6a92760d59f4c04d541f350d0e9da9ecf4c9449cee71053cea6ff94cea2f201cd500358cb157f8acaf57e9cca190a9ec7775441c4b22660c091c1beb5a27fa1b50245afb0a39d5daed84dc6adee8093ac7a3816abebde4aa101492d9e10740f9dbaa18b9cb977d399490f7a8e71f2ee8e1677be8db483678cd634678b5e2fdd8a2a2f6189ac57ef
  | 6, 0 => 0x17ffc42117e10d0e17c5553e171a684416ce824b158bf448133529ac12cda1631259de571253307a125197d3123fc99e11b3c69211700d37111c135710c24293108f5438102099031010242b0f70a8c10e9136120e389d870e179e560d5d10b80c33af110bec459c0b9938c30b9884fa0b6bba270b3484ef0b1235a40aa630da0a89ffb00a6d43230a6075320916b7ad08ebe27a08d31f6408acc5380860eb5f081444cf0805bff007e7170e0774e9b9065849ba060666a305e6eda104f44c3a04b6b3e704958a0f046bd804044e288603838d1f0371b48802664833025c319c0230eb230194858100f4ef0000b1c9cf00abbc3600a27298005fa0ab00269cb2
  | 6, 1 => 0x2e2099fb2cf3c1892ce5c8cc2cdc43ca2cc9a39a2c07dfb32b66a4102b5143a22aeda4a52a359b212a01843b29dfd10829cec54c2990344d2888992f282d96bd2810da0b26865b302568ff70252a8831251607302484b33a2482e91b24305e3c23e377e323d79c13239d57eb237b9b13233786312313ad4c226e10aa2269816e2255d5d42253daa8224b8d92223ba42021822437213df3e02110a0be20e0c8c4206289f42034d4b7201002601fda6a921fa76b981fa5d5e41ef41ce21eb67c391e78b8e51d666c5c1d168e6c1be7b8611b277a211b1cf6611aa6e2061a3d0cf519d789ad198d17751944e99c192a11a219236b021888d6351835ab3a1818d50e
  | 6, 2 => 0x4172320d40b7248840b316f5400a4f673fd10eff3fb4c70d3fa9a9d33f4ec6513e7a5f9e3e73a5743e2cc1173d1621fe3cc3300e3c9ec9153c9853053c5dacc63c5312243c33b4bb3c0ac64c3beb15943bd44b3e3bbe54363b56b1783b42634e3b3a36273b21c37c3abcc2733aad16a53a73ecd839dc095339677c0d3936a9f938e1e0e2384e656138155e9337b4cdb5374531cd3741da8b36f6d64836efbb3d36dcad023662dacc359d13c1355df11935515e4a345f24ad341efa4133a05d3d3363f467328aca9e3266bc243225475631d9530531ab1d7b31a1daee31a02f36311181f1310a5c2330f5696d308787fc3050aee3304a35582f483b882e3cb57e
  | 6, 3 => 0x563b33d555e3d27d55ac92b5554b3152542d213553a46f21535f22be5323d70652ea662d510dcc9d509c230a503df71d501f4dc44f975d444f79dac54ee9ab9e4ee91ecf4ed742014e6f0f944dc406694cf520054c68dfb14b4d747249e6b52249d9c8d549cc69fc497fbef048cc36bf488d192b482260764809b618479968ae475464de470e2b1247007fd546de16c04695ea464686cdda4674f028465a321146237b0446204c7045fb889a45c486fd45c42971458d6df14532aa9444cabbb844bcb20b44b6c0df4479b1fb44572ec34419b70d43fb61e843ed220a43e5b03c43642ce8435de62e43471a8543386d9e42fcd405424a521741a52c1e4185ee97
  | 6, 4 => 0x6939c06e691b1565689ed0f3686013be683d6be967f21c6967e02535677d18bf6753f92766e702de668cf683663b838f661fdf99661221b165fc64ec65f3be5465d6568e654869e96503fc9c64f5b03264d0dd39644b96a8644aa59763c55bfd6393a15a63703aad6220eb7f61b7425b6196188361403e7160b5e2cb60922cee603ae49a5fe3fe645fa184b15f8d49f75f3dd8dd5f0e00165ee3a7ef5ec906e55e2abadc5e11e71a5ddcd4915d723f8a5cf493135cc76fa45cac0bfa5c9e6b385c5491135c1f7d795bb9c71f5b1004795ac6730e5abc23045aa8717f5a980fc0585d8bf2583fe40b5821e45f57884c36576bacf957376fcb5707d901566e93e1
  | 6, 5 => 0x7ecb29517ea157677e9d41707e59f2337e3323437d7689c67d6910797d47b0b87d33b5df7d00abc77cff839b7c6ec3d77bf710407bb36f4c7baf92bc7ba5e2187b6948ff7a967e3d7a8ff2e57a55a4047923a4b078090d8b77fc2b67778cf71b772c75cb76db47a3760b7500758081ec746d3b227451e5eb7451403e743d7f2c741af6b873c31cb573bf584e734985657330ab09731430b77305d38072cdcd7971b2cead715ed5e2714141bb71027de270b1952e703eb69d6fdbab7c6fce2fd76fc6b7e66f868d206f59a2026f1856266ef957116ebda9806e8678806e160e666d41ebe66d2127776d10b29f6bbe56de6b9754d26b030fc06a4f947e6992136c
  | 6, 6 => 0x937b5ae3934eeea592cebc5792b60b3091ea492d91e17f4c915fb32190fe6af69073636a8ff5ef3d8f7a33748f6a90178f0b16608eeb88e18e51fbe68da9ec0e8d7b00558d753eaf8d5dfb298d3fafa68d1faeb88c49e8ec8c433aba8ba68ffe8b6345508b04360a8ace94388a63a37a8a2a56d38a259f5b8a247f708920de28887ffaf2883d5c6d879e6486876613cf87626cff87472a5887463bf3870212af86f5dfbf86ef7edf86e03b8886a183f8869f228f868327ab8607720185de2e418458da62841a96e383e0a10a8375ffde83693f6983381569826a217d821695a481c11138817831b181013640805e56e0805d509d803a1b14801ff7f17f54691c
  | 6, 7 => 0xaa281d55a9b80195a99a88b2a8af3da3a8af3249a894efc6a843ace6a7d85e8ca77f28b1a65274c4a63bd84aa637f28ea5a44008a58da79fa58d6d4fa455e3d3a412baf7a40eb986a39b7a2aa38004c0a34bb424a309b4fba292f0eaa2908ab2a23b896ba1fb5f17a1e868bda11eeb19a101e009a0e0154ca02ce8599ed08ebe9d821b439d4af7c29ce5274e9cc79a979c6e48f09c1a4d339bd36bf49b9880569ab270019aacfc5699e172f59917b46998ac1489987830c49842f1c29780e0d5976189cb975e2425974c202696d20f1496cbb19495d1c90195b77883957070c09569fcd6954d41449547e506950ef9b49444cde9941670f093c0977e938ceb78
  | 6, 8 => 0xc223744bc202b4d7c156b1d7bfcf18d5beb426d7be9c7b0bbe0c908ebdf661c6bdb1529abd9f3495bd8b39bcbd8a5df3bd574847bbf9d0d5bb9dd782bb384256bac8316bba759453ba16bb11b99f4c19b8c2d81bb81bc25bb7fc9f54b7ed124eb7c383f7b74d10feb737a979b6438f6fb6360cc6b6130e91b598b56bb5407a94b4fcad2eb4d3b0fdb488daaab4542daeb3e63dffb3e5fac8b33918d9b29308fcb22f309eb208c944b1f690a8b1657212b11d587fb0aa01fdb024657ab00fea7daf7682e6af68df96af5c6fcdaf549bceadd10f02adb86a30ad7a187dacff09e2acc2feebacba742cac97ebb8ab927ca7ab77db9dab41f826aa75653caa2f3cf5
  | 6, 9 => 0xd61221bdd5f780b3d577e0e2d4e613ddd3e3135cd3a67282d3a04d5dd36beef8d32ed75fd312a0c7d2e0db7ad2d0ac12d2c0acc5d29b8042d232f8a6d2235b83d1da36ead18e7747d0bfe6c2d03f21d4cfc91526cf57856ecef7dc51ce8e3d64ce189fc0cdd9f9c8cd8e383dcd82a3e5cd28b4f5ccd37b70ccb3eccbcca57638cc8fa5d9cc7504cfcc5a3076cc39bee7cc18950fcbc01c3acb71fff2cb355562cac7a9bdc9dc1263c9ba94c7c95db8ebc95033d4c85752c8c7f0592fc7ca9cd8c7861bf3c70b4d52c6a5f72fc5b2694fc53908c0c48b1a81c47c3676c40d5dbfc3e03a50c3c59946c3a0fa38c38a1c5bc2acbf61c28770f9c275dafec22591ea
  | 6, 10 => 0xef272c10eea7dcc0ee09c171edfe5a04ed8c200bec991230ec30d105ec2f96c5ec075da5eb2a3f7eeb046f3aeafad3eae9fe003ee88cdf7de8896a05e863d3c4e8438fd2e830f7b0e81a1941e6ec9396e5d9b427e50d9412e466a243e435547fe41ca1e1e36d62f2e36028bce269e89ce1fbfd97e1e7eb19e1896cdbe173c9f5e12c32a3e1016feee03d32eee03775b3df783144df332647df1d2656df0a4109def78aafdec19facdebaf1e8de213508dde1b3d1dcf8bdc8dc29082cdbd7da04dbbbbc71dba75637db58506cdad52ea2da50ac63da344453da239ad4d9ce8370d9c8de5cd98feaded9340babd8f20f72d87880afd833a3efd7ca5fdad6ee8333
  | 6, 11 => 0xffe7ed91feafda52feaf2b45fe8fe794fe2926e3fe192d29fe051beffdec31cbfdd1fec6fdbb9490fd74e6a7fd6b4db8fd28a7f1fd26315efcf636a0fc91f122fc54a689fbe22fadfbb3426ffb7ddadafb78328bfb4a4e2dfb28db6cfa8f7870fa7fe3bafa0dd59efa0b8c15f9c8290bf9632240f91554b9f7fd4caff7d2db5af7989c03f77c1b59f757feb2f72f3542f67356c6f6498521f610a41df60bfc64f60bb4bdf53bc667f4b0cbe1f476c5d5f44cae9af42c6aa8f3c55aa0f3845b3cf30dd6a6f2e6c746f2d56e6cf23c4207f2391b37f1978c8ef1848f3bf16e8120f13fcd1bf0131319efff03b6ef7c2fc4
  | 7, 0 => 0x2b73aa482b5f4e662b4545812acd28b429cb90f9292d2cac285450cb283dd1f726fb0d55250ca84924066418235b0c07234218012319d56922bc5d0a22b07b8222aef98622ad8182220aa06521e213ef216da7aa212c354e203dfda42034d4b71b9907581af302851a9e14f31a4c147b19fc30e919e891f219830eaa1910777818621e43181c5f5417f6334517bcfd9f16d6ef7a13941bc2113018070fb02c820f4aa93a0ee265060df7630e0d68bb470d2286620cda0e020cc2a0790b3484ef0b300bb50a2338b6092554e10921466b089344dd08822e420656eec804f667ef03cf5c3a03a250de0309039201cda44e0151682a0140455e0122d05000fcfdf7
  | 7, 1 => 0x4b98c8ea4b57c6664b34a0784962669d459f7b6245972e4c4562cdcd43b258674368eb07419e3b6b412ef61b4129dbd7412064d34097f3e74020f5e03f92489b3ec7a5aa3e51f3523dc481ee3d6dee8a3d2967b93d0fbf4d3cff10213ced43f43bfb7fcd3bd6bdb43bcef5e83b8fb4ae3b7419263b48106f3b3748fe3a6fa4eb3a4b0a6739ef598b3979f2f737980d69377b75573709602436d3393f367c16073630ac2e35a57f1133ecff2b33b9e97f32bffb40328aca9e32709336322547563127b7293114a8f430cc1678308eb735306a1fcd3012a4f72f2d898b2e9cb62d2e7adc7c2dc184ee2d51bdb92d1008de2cd722012ca630a72ba31bcc2b929a81
  | 7, 2 => 0x67aa7e8b66fae93366f7d17c65a0be52647dbc0564138c6a63bb97dd62fbb36862ecfa2a62c57de862a5c16d6235f7ab61a0d872616f10d0614d84076148c222605d774d5f81ac735de85f745d899d495c5491135c2926065bcfeda75b944e0a5b66dde15aa0b1305a53b4c65a45f7895943020458822579583be0e957fd923b57fbf91d57c4e2e256a6468d5651265d55cced1d556ce2415472ff415410a2e253dd725753a46f21537aaab6533f9a9f52b3627752aa725951929d06518856385176a22250c6227e508e6499507e30f250684bc050560ced5039929b4f8a7d514f3bfa6b4ee9cfaa4ec8a5d24cec19ca4c9e4d6d4c664e5c4bcd93aa4babda64
  | 7, 3 => 0x889328f58806e64e87b8ef6b86bafebb85eda97685757f1185690eca83febad683a055fe834234f4832aeabf817b45b7814c560f80ec98727fc0e2ed7f48a6dc7f4288057e9240707e417bfd7dcf1e9b7caa20837bac0ae07b948c4a7b7bc0b97b08e1b77ae4a40779f8f222797a44477967f08e7831bc0d77f41a39779e6d6676fcbf5d763d05bb763606e77631f954746d3b2274349ffe73ff768c73cd11c073a9e20d7304540b72e0ac527272a328726799d3716a2fcd714cfb16702cd9806f6b31c26f4922f36da002dc6cc0bcea6cb0baf66c9f95586c77def66c75b8a76c6e9d9c6c367c336af4774b6a4c208f6972781f68cbee9b67c202b967b5f9c0
  | 7, 4 => 0xa761833ea574195ba4cc3139a3e92315a2eabd56a2a009d6a28e3183a273bf4fa22aad33a0eafb2aa0c36505a0278cde9f7461539e2987239e1db3529e1592759d56f2c99d1ec7109ca1b0bf9c87305e9c2ab2b89b8d29699b78a8689a7a3d529a3d2acf99ead6d899ca790799972713998b3e8599627a20991f32b997e07a8c96a7afdc967a816b96300526954d414494ac0378948ce2759443ae4b93a40df693a1ca41935c096d92c034ee92be174f91f154db914146d5910b9fe390b8d5e99078ed189041d7e28ff8c5c68f158e358e1f30568e01b7738d7fbf248d13336b8c062ebe8bf79fb68b38d7458b2767598b1f3432894b72e88948a54189000b05
  | 7, 5 => 0xd0caf1c4cf61a3ebcf41a2fdcf1d97a7cda41de8cccb0285cc0f33edcbde24f9cbddb754c9db4ee7c8f5e218c7cda8d5c77acc7bc766d1a2c6d76162c5845fa1c4e216eec4a94bc9c406f144c3f85ff0c3e03a50c3c59946c357c13dc328ce6dc2887bd5c19c1e81c14f616ec11280d8c0fceff2bf8f4a80bf009d3bbdf27411bda258a2bd43fcffbd215f85bcf88b7ebce467c0bc4e2508ba8a2bbdb98cbdc5b94e6a10b8fd3be8b87262dbb80cf6ebb71e4c67b598b56bb5000b69b4a579f5b474ddb6b44a0bb0b3126bb6b2f56c25b1b5501bb12e751bb0fb8ceaafdf3261ad65ed55acd24b09ac7ce752abdaa921aab39a21a93fcd9fa863200fa843ace6
  | 7, 6 => 0xf1ef91bdf13fcd1bf0d71c25efceec07efc0c362efa7721fedf3372aedb9645ded8f1703ed426656ed3dd7f7eccbf35dea28c15bea2146efe95910f5e9306eb1e90e7425e8f82e2ae8ca63b0e859e6d3e7af6194e6fab65ae666f252e65c1748e5f1db91e55ac7d8e52045c7e4b97ddfe465d43ce3ce0f26e37c50ace3630c99e347c2abe30c4f85e2499bf1e1d6bd60e17f3be9e0d6c9dfe0a2e901e086cfcbdff1c2f5df905aa3df6315b0de13d225dd85028fdc5f0624dbd7da04dbd48d29db71b87fdb3e6c64db1f9cc1da733c72d90f5d3bd8b3dd5bd7767ee9d7333782d6db3336d6168a69d5ff1043d47d6096d2dc12e9d28f9980d19c27b9d1700e36
  | 7, 7 => 0xffd82e82ff636637fe062aa8fe053963fd6f3b8efd5a369bfd28d5c0fc4e6743fb39d4abfb0f8195f9ff35f9f9644138f87936dcf795aff7f7626ed9f5ff2f27f57e9960f578a7cdf53e36f2f476c5d5f474e2d0f456b53af315a581f2eedfbaf2c48082f2905f2af23743fbf21c4119
  | 8, 0 => 0xd19c27b99041d7e28bf79fb687b8ef6b3979f2f70fb02c82
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x121020000091102000000e102000001110200000061020000002102000000a10200000000050000000004000004010200044912020000000000000000000200000000030015011202000000000191150113020000040100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x400002000000
  | 5, 0 => 0x298020004010cc63108000807190463000028083
  | 5, 1 => 0x10000218463006001843108433180200843188c4
  | 5, 2 => 0x108440080018c060080018083308c220c4411844
  | 5, 3 => 0x421008000cc4308c031044
  | 6, 0 => 0x3114d11924328c65108a4a44b62d422148252502
  | 6, 1 => 0x81122329c210c483104578846118c96104e31485
  | 6, 2 => 0x488c02a525214c650802110c468851329c432d44
  | 6, 3 => 0x614a6129221152a688a8618894a922134c429546
  | 6, 4 => 0x1194410042108a24a485494852392251048310c2
  | 6, 5 => 0x2804613522120487912f788ca126222092611129
  | 6, 6 => 0x3084e330845352d308c2588c43204a314c651808
  | 6, 7 => 0x318c431529315c4488a61284231884324c6408a5
  | 6, 8 => 0x24548308c6699e4211262998a308463180931942
  | 6, 9 => 0x20c4643484515ea124d15a884188423088212943
  | 6, 10 => 0x10926299265244e210a2695262456e2084518922
  | 6, 11 => 0x34b120949488c23104611084408c63188628842
  | 6, 12 => 0x690823088252cc5210cc2a089111e2518c650882
  | 6, 13 => 0x108a581846599c44888251486725c41288b428c9
  | 6, 14 => 0x6984948926328c63284f11444100a4214a6810d1
  | 6, 15 => 0x30842880a920926108cc508a9290a85308c2bc51
  | 6, 16 => 0x4a44a128c63098a3184202485328c43084631865
  | 6, 17 => 0x2a9e22096288846335463108d690c64090663ca6
  | 6, 18 => 0x110421248f218845984451924308c529446118c9
  | 6, 19 => 0x210c430944594ca31045518464a942535c631186
  | 6, 20 => 0x4a20f1252648882296251094a108514a8d112886
  | 6, 21 => 0x33885108c44890e2886212de212849498ac32086
  | 6, 22 => 0x51940211c4510c2490651084429846318492a8a4
  | 6, 23 => 0x311e2215064a4ca410c9788a27a48a334a2
  | 7, 0 => 0x2a9451154529449128c5298424a8a431886298ad
  | 7, 1 => 0x4a5c411044708a5519c94908b244a5408a64bde6
  | 7, 2 => 0x518ac49526108c611485518494a845138c5518c9
  | 7, 3 => 0x2a4a41190f28922109855088649485130a6314ca
  | 7, 4 => 0x334aa218c9315a2208a221886514c56a52d5308b
  | 7, 5 => 0x11842208425114a4944a21149291442a8442084a
  | 7, 6 => 0x108c22a4a58a8454c0a58a4c62b88210a224a945
  | 7, 7 => 0x128a5288aa514cc115452a4a5125224888551624
  | 7, 8 => 0x295e5508a441125788c21148510882114a9510a5
  | 7, 9 => 0x4a4862088b214aa2ac4a494454252f22c45499a8
  | 7, 10 => 0x21546488498952429525218a2109255088572545
  | 7, 11 => 0x418a9308ca124494a56529082294c24a8842b0a9
  | 7, 12 => 0x51084128ca12946418af4a4c9508cd228ae4a4a4
  | 7, 13 => 0x51545114a2314c249586514a532549314a532ca4
  | 7, 14 => 0x290a41154a228aa10a2511085310442a945
  | 8, 0 => 0xa5294a5
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 1 => checkCutEntry dom_113 roots_113 5 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 3 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 4 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 5 => checkCutEntry dom_93 roots_93 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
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
private theorem z5_192 : ∀ i, 192 ≤ i → i < 201 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 201 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192))))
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
private theorem z6_848 : ∀ i, 848 ≤ i → i < 853 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 848 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 853 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304))) (range_split (range_split z6_320 (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416))))) (range_split (range_split (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split z6_480 (range_split z6_496 z6_512))) (range_split (range_split z6_528 (range_split z6_544 z6_560)) (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624)))) (range_split (range_split (range_split z6_640 (range_split z6_656 z6_672)) (range_split (range_split z6_688 z6_704) (range_split z6_720 z6_736))) (range_split (range_split z6_752 (range_split z6_768 z6_784)) (range_split (range_split z6_800 z6_816) (range_split z6_832 z6_848))))))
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
private theorem z7_512 : ∀ i, 512 ≤ i → i < 517 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 512 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 517 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 43 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 43 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 10 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 10 := S_125.noCircuit

theorem low_127 : Lower dom_127 roots_127 goal_127 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccccccccccccccccccc, 12, 14)] (by decide +kernel) (by decide +kernel) low_125

def target (x : Fin 7 → Bool) : Bool := (340282366920917910783657193388451610624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [5, 15]⟩, ⟨.and, [9, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105771__k11_aux

theorem PEqualNP.Outside.V_meta_105771__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920917910783657193388451610624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920917910783657193388451610624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105771__k11_aux.upper, PEqualNP.Outside.V_meta_105771__k11_aux.lower⟩
