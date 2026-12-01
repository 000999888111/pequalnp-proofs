import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102193__k11_aux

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

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffc000cc00c000c000000000000000ffffc000cc00c000c000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffe000cc00c000e000a00000000000ffffe000cc00c000e000a00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_126
def pairsG : List (Nat × Nat) := [(14, 78), (26, 90), (30, 62), (30, 94), (46, 62), (46, 110), (48, 112), (50, 114), (52, 116), (54, 62), (54, 118), (56, 120), (58, 62), (58, 122), (60, 62), (60, 124), (70, 78), (74, 78), (74, 90), (76, 78), (80, 112), (82, 90), (82, 114), (84, 116), (86, 94), (86, 118), (88, 90), (88, 120), (92, 94), (92, 124), (96, 112), (98, 114), (100, 116), (102, 110), (102, 118), (104, 120), (106, 110), (106, 122), (108, 110), (108, 124)]
def r1sG : List Nat := [14, 26, 30, 30, 46, 46, 48, 50, 52, 54, 54, 56, 58, 58, 60, 60, 70, 74, 74, 76, 80, 82, 82, 84, 86, 86, 88, 88, 92, 92, 96, 98, 100, 102, 102, 104, 106, 106, 108, 108]
def r2sG : List Nat := [78, 90, 62, 94, 62, 110, 112, 114, 116, 62, 118, 120, 62, 122, 62, 124, 78, 78, 90, 78, 112, 90, 114, 116, 94, 118, 90, 120, 94, 124, 112, 114, 116, 110, 118, 120, 110, 122, 110, 124]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [94790435622512]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x52132857
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154015401540154015401540154015402222222222222222222222222222222255555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000141414141414141414141414141414142200220022002200220022002200220055555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x23ca86
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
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
  | 0, 0 => 0xf83c0ef83f36836736bfffc000fff0003ff0ffcec73389c73d300006303fffffff0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa3d2ffa3f76976f76bfffead0fff4adfff4ffded7338bd73d72152f723fffffffadeb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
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
def pairsG : List (Nat × Nat) := [(13, 45), (14, 78), (15, 47), (15, 79), (26, 90), (27, 91), (29, 61), (30, 62), (30, 94), (31, 63), (31, 95), (37, 45), (39, 47), (41, 45), (43, 47), (44, 45), (46, 47), (46, 62), (46, 110), (48, 112), (49, 113), (50, 114), (51, 115), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (60, 61), (60, 62), (60, 124), (70, 78), (71, 79), (74, 78), (74, 90), (75, 79), (75, 91), (76, 78), (77, 79), (77, 109), (80, 112), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (84, 116), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 90), (88, 120), (89, 91), (89, 121), (92, 94), (92, 124), (93, 95), (93, 125), (96, 112), (97, 113), (98, 114), (99, 115), (100, 116), (101, 109), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119), (104, 120), (105, 109), (105, 121), (106, 110), (106, 122), (107, 111), (107, 123), (108, 109), (108, 110), (108, 124)]
def r1sG : List Nat := [13, 14, 15, 15, 26, 27, 29, 30, 30, 31, 31, 37, 39, 41, 43, 44, 46, 46, 46, 48, 49, 50, 51, 52, 53, 53, 54, 54, 55, 55, 56, 57, 57, 58, 58, 59, 59, 60, 60, 60, 70, 71, 74, 74, 75, 75, 76, 77, 77, 80, 81, 82, 82, 83, 83, 84, 85, 86, 86, 87, 87, 88, 88, 89, 89, 92, 92, 93, 93, 96, 97, 98, 99, 100, 101, 101, 102, 102, 103, 103, 104, 105, 105, 106, 106, 107, 107, 108, 108, 108]
def r2sG : List Nat := [45, 78, 47, 79, 90, 91, 61, 62, 94, 63, 95, 45, 47, 45, 47, 45, 47, 62, 110, 112, 113, 114, 115, 116, 61, 117, 62, 118, 63, 119, 120, 61, 121, 62, 122, 63, 123, 61, 62, 124, 78, 79, 78, 90, 79, 91, 78, 79, 109, 112, 113, 90, 114, 91, 115, 116, 117, 94, 118, 95, 119, 90, 120, 91, 121, 94, 124, 95, 125, 112, 113, 114, 115, 116, 109, 117, 110, 118, 111, 119, 120, 109, 121, 110, 122, 111, 123, 109, 110, 124]
def mpG : Nat := 0x3ffffffffffffffffffffff
def pool6G : List Nat := [58674072410736, 50832738250814, 118048995954266, 94687779171662, 66105407057214, 102388736094286, 60607748272190, 113486699839088, 116945186615386, 117781883923790, 58675015339565, 50815489110078, 66105407074366, 95911840411738, 16936521592877, 90409586863472, 66169831583806, 66105307197502, 66344885038448, 60607748337965, 118048186855514, 117901926219376, 66208486272318, 118022332051546, 66225901808958, 95894258932336, 111279083507312, 16935982821454, 118023139520602, 98317915934298, 91513394445680]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 21
  | 6 => 731
  | 7 => 2603
  | 8 => 1392
  | 9 => 62
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdc983d7e
  | 5, 0 => 0xf7688299f6445f5af39a9433f2c2f4cae3b83d94cbe4fa97c3a433f7b3c1dd58a15f1d529f9f10b88f1b882b799b82967252834b6c0a2b9c6623e57d3c13cb60346cb5301ce7d7841a4ce2210793c248047654f4
  | 6, 0 => 0x1435b3d013d034a813beb7b613863b64133958aa12b3e27b11cc76e71121f8c110ee93a110b4e7a6100e58180f01ab7d0eead0f10e97dee50e4f15d20e49802b0e228d240dfdc9e40d282a580d00aa460c70d6520bafa45a0b6fcb420b39fd0f0b2cbf290aca6ca00aa64aaa0aa5042409dd5c2c0902003f08d0c58a0863b3ff085054d5082292180808b1a807bf1c80079d6c2407179c1a06e46e1a06d2705e05793b0305730ba20557f08404eb2c550425aabe03eb20ac038c6f5b035738af02cde62a024d93530208112301e5ae7c01c6b552017f6c07012cd39a01294fc50124ae0b00ecb8e300e4b97b00d3bc6e00bf430d00bef6510088576d0069f1ef
  | 6, 1 => 0x2ae3a6f128ef72ff28d7bfe928d42da228a8250f289b413a27613988274de056270d9af626ba059f26b1db30266796a2264058212595c2112554cb7b251540ed24f74fc124dc53a52492db05242e5c0723dca28723cb75772388e114236ab588231ca1942264076321f4748821b7d722212a0d39210104b72030bffe1febdaa21f7c4d0c1e9618fd1e2bd6b41e22d3d81e1f39e71db2516b1d8a18d41d7b666a1d0951d61c3a3f8d1c18789e1c106c0a1ba014f41b699fb01adf3cc51adf24fd1a9180dd1a892e0819ab2a9d19a2f81d17f6bf5a1776efc3175ee7b81732883316acae38161cb83715634e77153271cb1488676d1486977c14820ea5146de57c
  | 6, 2 => 0x3db163a03d221aef3bf33cf83b8b1ec73b49e89c3b305d4b3ae994d63a9caae63a7f17023a6464d23a1572e339d3bc6839ce080a39cc400b394a068a38824a03387a67f2386e5ce6380da3c337e1ea7f37dbcef537aecd1437abf5cd379b9937378053da37161a5c3701c371368cab0d368c5a8d3679b01d364881dd36382c00360b9e88336763433339bb643313d60732b83d01322d21863201a9e731fe715f31e9fcc4319ed99730f8c67e30ef59a830d6b87e30ba5a9130b5568d3017fb3d2fa987072f71d9be2f65aea52ef9eb742e9800da2db2f07e2da90bdd2d8103c92d23ed9e2d1031822ca4b8d92c9fc4dc2c722a542c0753bf2be2e7a72b4bf64f
  | 6, 3 => 0x56a83b6c55f1f0d75540bb7454e4f3f2543f391b53b5d43d53678e3a535aabdf531fc35f518af517515b0354514e4e2250f764f350dc68d6500f70394ffc6e7e4ed51f574e3ca28f4dfd2a944d11eb334c9c7c2f4c71d1634c1573b74c0723424c049eb84be147f04b9675304a8180af4a722e714a4150294a219f00497d53b549316ef0487d0113478913e046f2ac1646b4fbfd45c0a23f458ef2624525d655451d71434513f2c4442f1a9043c694e44320af3f4311a39942dd3944406b17814000cd713fb0d4fc3f9476383f8ac88b3f83c2793f65e7f43f2916b53ef2c8b83ed470ff3e6ee3d23e6d54463e55655c3e2c02e03dff52983ddbb5d13dc8c218
  | 6, 4 => 0x6c6c7df86b7ba0716b3c9a976aefc79d6aece4e86a8133516a0c9de569ad6ab769643f506858906967baf87d67a0e497665c32d266202a506578b958655d0c4e653b50f7652bda6464a1566a6440465963e55c4463de2e9863984df3637704916301649a626e76056236aa0f618e8d3b617d9af460f5a0e75f93c5ed5f6839fa5f4e063a5f4d35705f0ad68e5ed1518a5e0cd01e5cce53255cb52d155cb45a425cb01ed05c988ded5c9178385c7a160f5c56cfc95bd947e35bbe0abb5b75dbc85b1dbef95ac3896d5a8e158e5a611b8559929ca0596abf9f59595037594311d45933d4205912eafc591270ca58f5e64958d62ae358a63bc3583bf508570c6b08
  | 6, 5 => 0x8595328a85876bed858214c6846c4b5e836b2d9e83510c1b834807d0833d030a80f50a1c80a79a677fc6f6717f2578d17e5fa4a97df38ad07de305bd7de191a77d7728b97d0b29ad7c92dc6b7c6b488c7ba544237b6aa6e97b687da87af5de7e79fe80ce79cd74b179ba7b6a7923f449789afcba7834c3c7780b706f76e90c5276e08272766e88ec75e8dc2c75ab1f43757427f1752128087510fa677336413b731f87ec730803d572e72e9172e207f4723cc39e7218e23171fb1f4671827a67714cac3770ff1c2270b43eed70565f5b7027dbb97009635a6fead9d86fc1a99b6f6609b36f0b996a6eadc2756de1cc956dbf22546d9857e86d376ba76cac5317
  | 6, 6 => 0x9d6c7fa69d4e59069cd7f5529c7280309c4c29e19bb913ce9bac10fa9b6b60c99b1c9c8399a1eade99855f43992c03d49920b39098d354db987f83bc9860d00a9762bdc7965048c595932e6095679b999553d65d951fdce394b104a994ad24be949ef855944514f1939557909358e156934267df92e8a07492a0a65291fc2bdc911f6a4790a0942490952a70907e80cf907b11648fe11c538fa740548e7910318e427e658cf978fa8cdb9e198caaba7e8c70764b8b84ab528b72df238b6f5a7b8b1a039c8a9d63098a7fb9ec8a36234e89bfe84e8960f98589485fe8887d42da883222bd881aec09881138458756b3688709e46086c0838b86bf7f7986b41231
  | 6, 7 => 0xb896f78ab8114c45b7da9ad5b6b5dfb5b606e7e7b59a7deab4c423b5b419c3a3b36cc8c7b2d9ff5cb2779262b1d98591b1c02771b18baf0db169cf96b0562649b04f315cb0139e27af6be562af612a56adf4fb33adeac037accfa52eaca7f892ac7093ecab4e7e14aaefd9a5aa512005aa35ff49a8e1d684a7f9c59ba7edf324a787d178a73a5173a725475ea6b57597a6a10af6a6293863a5e7ec29a54fc23ea53b599fa4c83a88a4416bbaa440311ea38cea23a38b7b3da380c918a36d9489a359ab5da3307d8ba2792b4da2599b23a19d8950a16a2909a14bfd7da1267f1ea038174ba01c54489fe13a149fd635639fa937339f10b2649dd547999d8eb824
  | 6, 8 => 0xcbd52115cb21e7e3cab14746ca9a9582ca7bb90bca132439c9bfff38c9a1812ac9a12d9cc9984b1ac9439cb4c94284afc8f59730c8d88206c8425451c7e7eeb0c7c16fc3c797583fc744b6c0c736d63ac72c4ad5c6f4f36dc6d2baefc6b51fbbc635b6e2c6307699c5d69b55c5b86fc9c4371b81c405e489c3c30b92c38f1bd3c3390253c2dbc266c214bec5c19b879fc18e893ec18e6182c15e70a1c067cfb8c01f2421c009b375c001035dbfd7d315bf92edb9bf70a5f0bf557c39bf40d2fabe802a37be4d8fd4bdf8c20abcc1cb95bcb064edbcafbcb2bc8bb8d4bc34f5b4babd0068ba93c345ba2c838aba2c5bceba170cf5ba0d62a4b994900bb96108cf
  | 6, 9 => 0xe270dbf5e20b11f1e11d200ce0a272b6e0459198dfcad65bdf9f2beadf4548b4df43ad0bdf0b4b41de5eda3ede2c2ce8dd5876b7dd42f536dce73d50dcc450f7dc5de1a6dc1bd68cdbb37714dba194a1db5e2894d9cc54e7d9c0cd35d991a198d8a206fed8594c43d8086b16d7f1e4ccd755e02bd741f93bd71ba79ad6f95bebd690940ed5ffd130d4a51f1dd4937518d47b68b3d363f4c5d326ddc7d2f13651d2d785eed26ab654d1ef4e40d1d4349dd12d4ba0d0ced049d07391b3d0236fbbcfb8b818cf9f976fced8ace8cec49cddcebdc6aace61779bce3f13f1ce180f3dce02369dcde12d76cd990ff9cd3723eaccb591dfcc761ce2cc600834cbdd043f
  | 6, 10 => 0xf6e03321f626d6d5f5d78a13f5ccfb91f51ee0b1f497bf82f4933cd7f490ecd5f3e6424bf374554cf3451f34f3284a41f2fa4a83f1cf5330f1cb5133f1b9dc37f19ffd76f184c1bef1628940f133acfdf0395b96ef67062cef63c25cee9fb8c1edcfceb6ed040e66ecf8ef00ecf4126decc96334ec2b55f0ec221862eb733f74eb41f79fead5c886eab64c2eeaa7b4c5ea5198daea1f7193ea03c2e0e824142ae7d1f96be7ac0757e74f12ace704dad0e6cd19f1e6a69c8de67a1a15e639d85ee630eb4ce6190c4be5b7c3ade567b556e508611de507d68be4a5e4b8e49e8dcee469d788e4547855e4081094e3b9477ee38b0330e34d3208e3157cc8e2bd823f
  | 6, 11 => 0xffb3482eff64e739ff20719bff16bb32fedd3407fed3f6a6fecc3ef0fe445f51fe0d89effd8f7035fd2d8d62fd110ed6fcc3a50afc82dddffc1c3412fbc44db2fbbe1c20fb8af428fb559613f9b65f74f91c27fff8f912c3f8dae737f865fa3af84cf3f4f7bbaab0f74454a3
  | 7, 0 => 0x65e0f150653180c06477c68064302cb0635cb10062a64c90625404d05f3d59705c9aa8f05c4722905adbcb605a2884c059368410587632c056c0a58056a15c805576b580544045d0538722e05382aab053151330508f76c04d04f7504c8ed3704c274a204b3b9c504999e050453a71603d14905039d8bc80342b7420307533203037fac02d6b59702cd2a1102c36ffb02bf725f02af43b602a8b1740285c8da02608f5602451e7e02364a080218019b0217769f01db182601d9bbc601c8edaf01c0a2e70195f83c016e3773014f16710149ad360124ae0b010903cc00e3454100dc2c9a00bd33700075e4c3006f4674006590fa00569969002734cd0013caee
  | 7, 1 => 0xc51f0e90c1a8ae60c19d8830bffd62a0bfe21200be626c50bda75390baad0170b5bab720b54e87e0b4e86960b4507a70b39e2650b37ca880aef37990ac65b250a9bb57a0a91bd830a8559900a6f5a300a6e173a0a5779500a54bc5a0a448bfe0a3ba75e0a35e04f0a3338700a0e18860a04f85209e8b8d709d4292b098bc15f09892a5e097a66210975d7d20944c5ab09380fd408f32e1e08a9fb46089a90f10891d3ec085b414808426d4b083b5b850827c1c507b3f6a507b03a6b07986884079798d6077c03980778739c076ca8b50752c675072f7f9a072b8fbc0702ce9706eb86ba06eb5efe06e6829306ce89bb069a9c1e069311150679547206702c4b
  | 7, 2 => 0x137d159a134bd769133bc21e131525f912d65d8612c267c912a4adf71268faa012595b24124acf1412456c1d123acfc012373fbc122445001217d218120d0f3e11f06ad911ed677b11ec4a0911baf47f1198a3781184775f115b862311523d8b1145afce1105c6a51101aadf10fa400110c2f50510b8574d10a46f9e1090d49310820ec21062d7fb105286ac1050cf87101631ce10042c160f544ec70f3ec5f50efe9d130eb4685e0ea52b100e9bbe830e8e90370e7231730e6fa2b50e617db40e393a150e34febe0e150fb00dfd8ba00d903e330d69f8b30d3721ed0d1410b50ce706bd0cdd0dd30cd661dd0cd142340ca67d530c7697f70c6a32600c52c671
  | 7, 3 => 0x195f3bea193520121931313f19230430190ee44f19011df918c6294d18c41f8318c2ec0818b84a501874ded0182592c01815c0da17f3691517e67a6017d0b1b817c643f817c4581e17b4472e17a400b5179f56e0178e88c9175808f0174f322d1727759e17115e6916e0664516d9da4616d5794f16a045db1666cf1b166030cc165ad6cc163d2d1716338ce7160187df15f90cac15f78b8c15e1007b15ce4e6915c9631715bcb09215670eae1566e6f2153e33c3152fb4ee14ea121414e9bf2214c20e4a14be8abf14a557e014a27132148b7a5c146ac20b14415da41403919013f7d32513f1825713d5607813c0d07813a9910b13a885501399e5af1385109f
  | 7, 4 => 0x2014f6c6200418631fec122d1febdaa21f8a97fe1f545e271f3c79491f384a711efd96b61ec9a6f71ec642f01ec5cdd51eaa42ab1e89ccb61e6fda161e54eed61e4bb9171e42d59d1e164d8a1df8bd821d71e87e1d6f7c091d2d173c1cf51ab41ce107711cdae5cf1cd9d5571cc6d5fd1cbc460c1caf01861cadccc41c9b82401c9097a41c8e841f1c71e4881c5e9a9f1c5b2ca51c1b4f211bf9dfd31bf5e1041bbca6341baa94c31b81a0291b7a376a1b6db82a1b591b101b4533881ae869901ae259f31ad7126d1acd78dd1aa030a61a8af6b41a7b5e1e1a7698891a609bfb1a1ea21819f6988819edad7f19c58f4719a37236199cc2f1198d37cb196005fc
  | 7, 5 => 0x25efbf8325ea264325de164a25d0e70c25ba81a2254d36b02543d5b82534f6d3252e773f252993fe24e08d7224dbb8c024d2d63e24b64aa324b20196249ed592247d0fd32457c973241e76af23f4142323daaaca23d66c0123b3352e23a2aace23977c0c237cdf75231f235d231151c22304fb0d2303c0fb22ee679722e906b422bed460227764612273fc402271615e22508b8922454975224177ba2238671a2233433e2210902221e0260021b8a3e12191fa81217042062133f628212098c8210621ad20eef90520e0c95520d44a1520b904b820b3af6f20ae554020a7991220a5f121208cfc252084c1bd205b4efb2057ef312037593c2022f7f5201b7f3d
  | 7, 6 => 0x2b41ce8e2b3f4dca2b2ee6b12b05b3142ae907422ada22932ab7031e2aaf75172a9d14172a90604b2a7f57d22a5c92ff2a5397032a365acb2a2a827c2a23f4e029ffda8d29fb7a3429e3487529d8b8d129bbf25329689b0729529a61293cc1c1291bb89a29118cb728fb3b4428ef72ff28e7344628ba906128ab0abf28a985ec2899f5ac287f38ec2879f2b528727a44285c4dd928487ada2829122c28124cda27f01d0327b71d7427b0a806279ef905279bda77279a9358277ca5ed2774b6b7276c2f192757fe68274327e32738bc4926bde4b62699e792268b58172689abb7267858ab266ee026266796a226668a43265d76572650a4c82647d3f226041914
  | 7, 7 => 0x2ff925e82fd35c222fce003c2fa77c282fa0901b2f96fda92f45eb3b2f3605002f2ce4cc2efc0c8a2ed47f692ea7b6542ea2529b2e9e7fe92e6168eb2e5e87332e450da42e44bd4a2e31d6302e2d98992e2bc1752e2af0ab2e1b1a982e17c79a2df7d7e62dd1e7c02dcef4e22dc2dfc42daf0cc52d9f33e42d964cd22d4b4a562d3c4e342d0ebfc12d0125432cfc5ec32cfc46522ce16d0d2cc663a72caedf972c9b14692c8ff57a2c8b66352c76e7bc2c5edd722c5170532c4f33532c46766c2c0bc31d2bffecee2be875e42bbf38c12ba9d5592ba14e5f2b92157d2b8dda0b2b88a5ca2b7649282b67e2f42b6264c42b57f9062b57d14a2b4d2cc72b46e281
  | 7, 8 => 0x3675ac1536652eb0365c1b033652973f364a8554363581d9361313f135fff72035e429ae35a76e19359d674335758123354007b03539ee0d351daba13506e00b34fde58b34fd8f9434ee810e34dc0e5934cc2cbc34b1ebf2347febe2347ab70e3449c641341521d8340361eb33a2557d338539b5335a973e3352c3963347d5dc33153461328181fc327c845f32607e9c325632be3254bfcc3233e70f321b92e7320592b63204fa4d31fa49f931df1fd531d1f65631cb1f3231bf4deb31b117213164e7e8313a5c54312a6a6f30ff640830fe9cc530f8a76830ed730b30ea050630e893b330cc821c30c1874830be6335306c48763065364c30166e862ffe6520
  | 7, 9 => 0x3d306db33d0b30453cef233b3cc3b7f93cabcc2d3c9cdd8f3c766e513c763adf3c7613233c74cccf3c5ebc873c58ab683c26095c3c1d7d8b3c1464d73bf33cf83bee5ee53be07fe83bdd40a63bb55a9d3b8824803b801cbc3b4a39333b41eb9b3b0067963af7f12a3ac8ab9f3abb8bde3a969e1f3a7bb9cc3a7aec1c3a6dfa2b3a5873ea3a2551873a04e49639e8fa2939caa02339900e2339886664397f8a9a3969f3d6395d73d2395bc27f3935733c38b4604b38ae67c7387a67f2386169bc3841fa8b380da3c337e546ce37a12713377d400337754f5e37364ba436ee023836e9061036c2c61036ae235836a54b323698b3b8367e9fd2367e3a473679b01d
  | 7, 10 => 0x438a343e43544937434e2aa44345535f42e5da05428ebcaa428bfec14264aa9e42608009425f5adc4246cc51421ddd714213fc764211d02241fd432741e127b141dca50e41ba6c904173eeaf415977994128b858411a7ed940fe280f40f69d6c40f24ed140ebd22040cb0ceb40c821be406ff8b64062af31404261af3ff6b5433ff50f153fec9e6d3fe06fdc3fdcd75d3fd77e7f3fd7371e3fa462ac3f61959f3f4e59103f4384b93f3526313f0ca2f23f0028873e87bd2c3e86c70e3e8150a83e43a00d3e4151ca3e2400eb3e06d4c33e02b9c43df88bb43de04a3d3dca7a093dc8c2183daeaf7e3dab0aa53da1925e3d6d90453d6446dd3d57ec1e3d459d15
  | 7, 11 => 0x4a07da0049dd75b74991c11b4982a83a496638ed495f0b0c4943b9a2493fe198490a59da48eba98648d1af4748a6f85548a0f85a485aadf048471d16483e998a4803ee5847f4ffc147cdac8a47c2e0ae47bfe5134784e9054776b23b47690df24763d51247459269472c79c2472b46ac46f2ac1646dcc42c46a7880d466e5e984654d3a646343317462bf69345f5b28c45f0d75245eb763a45ea104045e23fe945db94ff45cebaee4598f8e74594ea5f458405e84579c2eb4567e38b455d472e45553f88454df6fc45436948453e4e04452fd3f844f1f74244e90a1544e4184544b4b444448f6a41446036eb4424224d43eeb5a243c3903843c02be1439b6892
  | 7, 12 => 0x516161f9512140b0510786b550ffbcde509c515d508cb812507260ed50163bdf500991ba4fe997fa4fdeef984fdc9dd44fd24aa64f9b58fd4f95f2914f794c924f56b0d64f3dc68f4f2f8ef04f29e0d14f2366ae4edfaee24e95a0e14e663a524e50438c4e350ad14e0cadc64e04f6154deb8f024d76db8b4d65dc454d3d5fe44d3320ad4d05dc574d005ddb4cdeec904cd1460b4cc609794cbf4ce24cafc42b4c83a5fa4c7a7c9d4c6c56834c350c634c30b8a94be2eb4c4bd606374bd466e34bcddd2b4bc22b444bb1fb6c4ba9c4c84b7097a64b6418664b526d134b4903c74b0b215c4af7ca634abd17144ab3b23d4aa191504a77870c4a4e73654a0ee071
  | 7, 13 => 0x57628f555756bf3657497ff55738a9f557070c4f56f8a74456cf2e8f56b5173b56b3e7e056a319c9569c25a2567f2d7856650c99564e7ebe563011c75627727b55e79f9b55e5f96d55e3890655d15a34559d3ab45596417f556ef3b355681191556324d55560122955440f99553a35f4550f262354ff352254ff0d6654f0ea9854c5c3a15476faa35462dc165428944e54096d6653fe502253eba1a953e2c52953da855c53d69f4a53be1ef953990b0a53877f185353376c533f520a532dee845302960f52f635d452c8439f52bede4352b0354c529265b7527c3460526e55635246ebc5522f72ed522ec7565225c30b521abe4551d60f3151b27c0b517d8ba0
  | 7, 14 => 0x5cb7b4485ca815a85c96a4085c8581a55c7a160f5c6f7e7f5c6f06355c5f392f5c5e381e5c40e5725c2887bf5c09abb45bffbba95bf9ce315bf685265be1c1aa5bc1c96e5bc0aead5ba47d135b8875b95b72c7095b5bdba75b50d13e5b4e31865b2f385c5b03cc9f5ae670115ae63bb05ab5f5015aa9b1995a9e3d925a9269665a82492a5a6ac51a5a659f515a25d20559dc7d0d59cbb91359b96e775991bd9f597b1e4459775ad45973576b595d7527593432a15913de8958ee558458e63e3958c9fb5958b8397f58b6388d586b5a9a5852ae15584142ca58261b23581f72685801c42a57fe302e57eebc4c57bd690357bbc0105790f39457896fd0577cac46
  | 7, 15 => 0x62c30789629bae85627dd0fd6279d8166252273e625000bf624cbc896236c44d62369c916220231a621c3cdc620cfb826200f11861c56d4a61c4ca0961b8fef361a38306617bcd026119da7261125dfa610723526105ed1760f4fd0160f4b70060b1a4a160ad96c660927ba8608021b6606293f3603d677f601628c4600c5bfc5fe8db155fd157055f8d5de55f80e1005f7e4f5f5f722f0b5f57bf115f4875a95f24a6265ef28c9d5ee1b02f5ec6fa7f5ea479365e91c3d35e7a70745e21f32a5e1458e55e1180a65e08714e5e0501665dfd2e695dfc1d035dd1ec855dca229c5d8657255d81b6995d448e255d41aa925d2251fb5d2039a05cf5910d5cb9cc0e
  | 7, 16 => 0x69d17f0b699823836991849b6989a0f669840b4f6983ba13695d18486937a9b768fdd11e68e6710468e44eaa68c8312968b92df768afb5526884795d6880bd9d68631a7e685d4325681828b06810f87c6810395f6809bf0f67f50e0767d9a4b667ba188f67a36444679e9220679d2e7c67886c836770f19466f2a25166ea559366afd55566ac04f5665c32d266411bde662be2156604f7c465a3f96a659035e7657fefb3657748676566451d655879f064e7d4c564e4a61b64cfb05664a7e10a647e4f74645d12ab6458954e644556d464319198640b0b2163f9c22763e67dd563d7187c63a8c23d638adff9637cb3906349f9096322d02c62f609ef62d1bbfe
  | 7, 17 => 0x7137565e7118d44170ff8aad70abd6ca70988420709007b3708c04e0706e7105705a60a2705096567047e444703d20ac6fe36aab6f703ef46f2750e36f0d31046ee49ddb6eb3f09e6e86f26e6e7d88a06e7d7d3d6e6c0d696e6463096e37b2066e295eb96dff6f096def1a866dee6d9f6de910696dd475796dc9ac696dbf22546da50fba6cfe579d6cf2dada6cf2899a6ce583776cc31f496cb302d46caaddd26c6c735f6c4a3ae16c3955c36bdbbe3f6bc734426ba53ddb6b9178b06b7f01cc6b34f9f16b2975c86b181bb96b12ba756af397156adc34cb6a7ae5b86a7750716a7398016a714c586a5d6d8d6a4401476a3c36a16a31dc946a09992e69fa57be
  | 7, 18 => 0x7774cab1776d562d775bb9297756b3d0775303c2774daf857713c9a1770df73176f2570576e90c5276d780d676a42ad4769aab27768628ac76658cb376547652763c3336760eb67b7603029975e9fdec75d861e675b65fd375ae762f759330d2758b4a9b757ec6317570c6d27567283f7550630f754723c57542fefd7516bf6674ffc07c74fe44c97477b381746f70fc744b2fc6741914da73fad5ba73ed845973b93c3b73a5f5c373a42ebe7395e601734c64ea7321822a731dec5973196ec27318b35072bce2ca729972dc726aa55e7265fc27725cb801724b4fc4722e46e5722a6edb7228215c71f9328571f0a60171b922287187a637716ac3be713c407e
  | 7, 19 => 0x7e2b6b0d7e1641fe7e09bf007e0913087e01dd267ddc08ac7dbea5f77dadb6747d9d1b4f7d96e0037d7f39fa7d595e407d58310d7d573e807d4e079d7d0305217ceb1ffd7c674eb07c64985d7bf5e21c7be6b32d7bbd82d77b92d5907b6994847b6057077b4e4f277b4e07a07b35e3317b2cdee67b2665c67b2246947b205a2c7b0f8c157ae5581c7acfa6757aad0ea97aab8b4e7a9af9cf7a94adbc7a7d51517a4dbe1a7a38b0567a2c394f79f6d08479f31e1879d0a42179cd94e079a807f87994591679473eb6792b006d790c87ae78c4a3f878975718786ac26e78683396785591a87843119678273e6277d0a06477b1e1af779190027791050e77848f7c
  | 7, 20 => 0x842f58ea842ce8478429fe2384289c5e84219e82840eb8c684068842840328a083e2b03383d8973a83d5cc5e83d55b4e83bdb7d783b5fb2483b3d10983af9dc383ae567883a1def08395fa128390101483631c4283420aeb8338b34d83134f6283089a6582f8317e82bdd06b82af60f1829bc4ac829a64a3828dfe7f82649a208250d81882483f6781ee2d0a8168d1ec8159c9f08139b63e812d36fe8117643681123de180b740cc80b0623380980f6f808509f280761e00804fcc118031dae5802d20f980174aec7fefb15a7fcc1aaf7f7740317f480f877f1ebabe7f172dab7f16c98d7f0d5c5f7eeebb767ec36c387ebd748f7e738c597e69d7817e36f140
  | 7, 21 => 0x89717e80896d434e89457391890a3ec5890a1709890870db88f3d1a288eb1ddf88dc4f8288db1f0e88d0d83988bb8eed88856b3a88724b468861bad6885e78c2884a06e78822531b88100a5d880cee86880affe887f7e5ee87ef607b87e6404787df43fd87d8f01a87bd0df287b2204c87acb57887a8c8a6875cc5a7875bae168750cffc872f0a3186ef078086e9adc286d4761386b856108698f625868e9052868b433b868681738681511886798d9d86721e108644defa85d803ac85caad4c85c8c0fd85939af08561294c85325e8684f56da284f1a8d884bc4dc284b54a5f84a63bd984a2a9738496e31e8494ef1284948c63848f9194847892e484554d61
  | 7, 22 => 0x8ed7b53c8e71c3668e70a8f48e51afca8e4e612b8e4a8ecf8e441ff08e223d3d8e1e8e358e1d882c8e1bccad8e112fb38df3f5888df2c8258ded54008deb1aab8de4625f8dc0fb368db6e1138da15e9c8d7cb7618d67acaa8d5a122c8d4c72af8d44168d8d38fc838d32f1478d31ab898d2b7cd68d2739828d1b7e4b8d1a424e8cd964bb8cc4c84d8c8f94688c70764b8c5bedf68c54985a8c4661908c3351a28c1c911a8c1bf0918befe1b18bd8affb8bd3b9018bbf66068bacf9c18b8c1a448b313f378af201d28adf24788ac96ee18abe55c88aac553d8aa6c8a88a89fb078a0e8f9289fc154189f3052f89c1a69789b3c79a899abba3898c180c8973e9a4
  | 7, 23 => 0x95738f3a955aa24e95567c7d955296eb954ffe07954e69d195100f30950e478c950e31d49506cb2f94b4569094b104a9944ae957942894c8941b732b941a97b693ff3e4593e0da4193dbdd1893da54a193b4f316939290c4937bc7e493646bf09347b7de934059459334d6a19305119f92ec477e92a0c6cd928f3749928210369274313992165aca91d10b0191b43b4191945fd99181ceca9172b72491519451913362cd9117501e9113a2ba9110daea90fb7e4b90faa97290f27a0090f0952e90dcb83e90c20f4b9079741d9066cae39058f42f9033c7bb9021a2cd901c17b58ffa59268ff1716e8f9cdb348f9c8d7d8f81c05e8f4736618f0439188ee76eb0
  | 7, 24 => 0x9bab27c59ba8a2929b7fba939b6496b69b53d81d9b1fd6049b0e5f319b0d9c679b02a3d69afabf3e9ad295079abd2e659a9a9c9d9a8db0ae9a74c3bf9a71029c9a63a1d99a5d01ff9a5a1d339a552cae9a53094c9a3e72399a1ae87b99ffa31e99d39a8b99c2e0bf99a96ef699a7df6a999572f6998ff0809987e4d79980fa6c99410154993a63059939ddbc99283a1e98f4315a98f0df74987f3c65987ee8d798203fea97e1972497c78bb997bb0c7997b63d41979656a29762bdc797457b0a97258909971b8fdd96c9241496c5a9eb96be1b99969f2afe9677253b9675137a966ae86f9661c83b965f42d8965daa8995d7360a95ac90399592daf69575994b
  | 7, 25 => 0xa20951b7a1dd5d1fa1d039e3a1c4a359a1bba7cca18c6aafa17cfcbda1631757a13bc272a1340ca8a1237ddaa0d8e4b1a0c97d86a02b5c09a020cf0b9fc1b3f69fac8b849f9ed0dc9f73db939f5f43ea9f4083149f365de99f2dd7079f0120089ef5815a9edafe179eb28dda9ea443139e9ddfd89e9673539e85bb699e7e74ea9e7d52aa9e7b9da39e5a14da9e57715f9e5494c79e51789d9e4b06549e3937269e1e2fe69df5cf459dede79d9dbfc3e49db3b2ca9d65f69e9d65316d9d2c109c9d2030b59d1ccf2c9d1992669d1829b39d020e569cf5ca789cf37fb29cc42ee09cbee8b19ca0039b9c76cb349c60dd669c54ffba9c542b6c9c1267809bdba565
  | 7, 26 => 0xab0af419ab05ec51aafa63baaaf7b587aa91324faa1d5a1ca9c9db72a9be5ca7a93d9ef2a92d2baba90c755aa8dc3fafa8aa1022a8984b13a89574a1a872fa8ea86f5cd3a8651b91a84df81ca84c7657a7df69cca7dcc229a7d3d57ba7bcc1fba7a52599a7a2c918a71bd314a711bd3ba6d67604a6d10054a6c8dad4a6292400a626a7f1a5fb676fa5fa450da5f962d5a5e05e28a5df2d46a5b70c88a5b63417a53b599fa538f508a5285e4ba5131d6fa50d1fa2a4dd8c6ba4d64457a4d55030a4cde5cda4b7ded9a4a9a228a478b6a8a46037bda454e127a3f4557ba3e7e7a7a36da1b9a3120dc9a30fcefea2e7a993a2d4b0bba2c6791ca241b000a23591f7
  | 7, 27 => 0xb0545d2cb050b63ab03607c1b01f7f16b014d90ab0121dedb0040d53aff6235bafdf39f1afc067caafbf71ebafbc9eafafa095e0af7c2f46af4ca8e9af2ac814aee51bb2aec2a81daec08c48aeb9cc74aeb1f0d4ae996afaae536968ae42d19aae322b3fae320383ae20ec86adf88a58adeeca6aade9067cadcf8617adc0bf04adbefb81ad97e07ead89a750ad87244fad5428b2ad4d9ebcad4bf114ad3a037dad17eb54acf9655dacf8b329acc4bd5cac9d4b7eac910fbfac65e7a8ac5bd2c7ac564c50ac52b293ac2c6002ac20b071ac16f3faabe451f8abe0428aabc4f88baba20c32ab951a5aab8d39dcab54532fab40e85fab3fa912ab392a54ab2b35fe
  | 7, 28 => 0xb74b13ccb725aa10b713d307b710088cb7006928b6b87180b6a0808bb678c9cab6687e4cb6584a1db63d3effb62bb33ab6149251b5f12616b5c738d6b5c72fceb5c10d88b5a4d64fb59fa9bab58526fbb57b861fb55bb435b557d550b5179399b4e29900b41eef73b40f1e9bb3f28450b3e0c6e7b3a34628b398956eb3839ff3b34f9867b3467aafb2e5cbcfb2df5fd5b2df2d80b2de4f3db2cbb00fb2b0923cb2ab3aa7b2a1d77eb2789a5bb2754e97b268be6bb2115aa0b21132e4b1e481e1b1e2c690b1c24a7fb1b5e6b5b1a56d88b17be717b15c40dfb151df95b14dfac3b12b8a76b11e3baab11cd10cb0d2a5a4b0c05a58b0b93c27b070b436b05ddf64
  | 7, 29 => 0xbeb6a4dfbeb18fb5beab417cbe4a9776be44c167be3befbebe2ad96ebe1065d6bdd7fd38bda6d551bd816734bd7b3ee4bd67066dbd482c64bd2f0dafbd18fb95bd166e26bcf52ed7bcb82618bc62989dbc440992bc38850dbc36cac4bc003497bbe8538dbbe2090bbba7e2a8bba71e6fbb8f9513bb8b5491bb839cd4bb5cb988bb4021c0bb3418a8bb0557aabace1b3bbabe8c3abaa2c51eba7e2584ba3f7f97ba2c5bceb9b383c1b9940769b951b987b94fde4eb9355c5ab9012b50b8e17e1bb8c36772b89c9b0fb89a4bd5b875425cb84bc6d0b846c6edb8160f6db8016024b7c8b347b7ae08a2b7abe818b7a26cdeb7a1f54db78e6097b777c4cfb754e947
  | 7, 30 => 0xc522a6e1c506b13dc5049210c4aab6ccc463f80ac45af3f8c42598aac3d0cfa5c3a53f24c39dfafbc3931b8dc370f812c33e8f23c30144a4c2e1893ec2dfd697c2d18c7bc2a5a972c2931cfdc26c7280c25b691bc24e5a2fc244f79fc21db6f2c1ef4465c1e6d52bc1bd966dc19b879fc18604b2c16ce0f6c1609695c15ab574c1322c55c12ffee5c1275bc5c11c134cc0c99b53c0b3447cc0ad0e6bc0979772c07bc497c0666588c047c27ec041c7fec02a43eec0116838bfff0248bffec577bfee87bcbfb78c9abf9f4a40bf96f89dbf92edb9bf861b63bf83f7c1bf82158cbf7ad17dbf4c849dbf3f0888bf3a9d18bf2d29afbf1fe768bf16cc31bed35d5d
  | 7, 31 => 0xcc478247cc057ca9cbeeca11cbedf5bbcba16045cb91f61acb82671bcb8040fecb761153cb48cbdbcb214f4fcab28e00ca9d12e7ca0578e5c9f1106cc9f06b21c9815435c952a32ec951df9bc945605bc92ddc4bc909674cc8f9ad78c8c84686c8c44279c8b49109c871f6cbc8677298c861f688c8425451c83e3575c813aa97c807e7f0c7f61b65c7e6de3bc7d6f5bac7d6cdfec7afff06c7846e85c76e04fac7699c7ac73cdfefc72e71cbc719b769c6f4f36dc67ed741c66834e2c6582877c639282cc627700cc61e73d1c5fce653c5e44d54c5c6048cc5bbbe75c5afee9bc5850d05c577fa23c56630fac55a2346c544ca0dc537b917c5321e52c53154c8
  | 7, 32 => 0xd1d9204fd1b12bfdd1a91410d1a54692d1817556d17678aed16d7dc2d1534cfad1516c83d14c61b5d144a0a0d140a754d130158dd129873cd0f9b3c2d0e8f49cd0e5cc5ed0e5aa67d0aaf3fad06dac55d0563805d0344fcdd02833bad0100f4bd008803ed0070b00cfb91ec9cf8088dccf6612a8cf407144cf0cfdf0cf007eb0cebd4ff2ce860bb7ce7c4248ce638dd7ce53eee3ce428ef9ce3f13f1ce229952ce21b9b5ce143b7dcdf4766dcded8847cde4a846cdd1fc9ccd97494dcd88ff95cd88a925cd886acdcd679067cd3d5fe9cd3421fbcd2dcdf1ccfe52ceccf20270cceb452accbd058bcca371dacc9c318dcc88d239cc6d2b70cc6544b9cc493475
  | 7, 33 => 0xd755e02bd74b9fccd747250bd72631afd7081d77d6ecf6dfd6cf9d79d6cee20ad6b81969d69cd7bbd6901927d67b275fd66adc9dd654ba97d64c5e49d63f6ad4d633f60ad63069a2d62ee011d625efdbd6210114d61d082dd6076318d5fe0f03d5f55755d5d34a53d5c87293d5c22955d5b26c0fd5723b89d568b0f1d56132d8d53a5323d4fca1f7d4e71ac7d4c61c2dd4c4beb8d4b8aee9d4a41cafd4a27a0dd46da0e1d4467142d43ee6d4d42cda16d40d082cd409145fd405f18bd3c8e790d39c51fed39c43abd39c40ead3984e2ad34c6c91d345fb93d2f4a8c9d2f06e18d2c617f7d263a3ccd258d557d234f3ead2239776d202a09cd1f036bad1ea8f03
  | 7, 34 => 0xdc9f5b07dc8abbcedc8733d7dc53bb0bdc48edbadc3e8f5edc31a644dc2f9540dc198727dc185a64dbef145fdbc2816ddbb81640dbb49797dbb46fdbdba99926db9571fcdb8b9fa6db8828b0db8792ffdb6cb036db57c61adb5596eadb3e4505db2d59dedb0b6f7cdaf1cd85dae8fa02dae355f5dad63e3ada78f9f4da4d867dda222d67da208f12da17b84ad9ec8cf9d9c529f5d9a827dbd98405e5d969bdaed9657497d92f797bd92e15f4d91d90e1d90c5cb6d902d596d8faaf55d8d29febd8c49050d8c1d1d4d8c02ba6d8b8d13ed8b84927d8b3a6c1d8ab8c6dd84c0d0fd80ace98d7eff94dd7cd678fd7c0e84fd7b888aed7a57b10d79fc674d7992954
  | 7, 35 => 0xe2690cf4e24d3f82e2446f84e243d4c0e2269ec9e2079320e1e899f6e1db0a1ce1d46842e1b23c2ee19bcdc4e1843e2ce182e072e14cbadce123dac1e11b01c6e0df838de0cf0ae9e0cbc117e07ee5e7e07037d5e06c77bfe05786c3e02ea024e0277a65e01c9ac7dfdd4bbcdfc005fcdfa6d682df87101adf7e4a35df6f9a27df5e8ecfdf565032df358e02df0e1470deea97d0dedfcd84ded644f6debbf3e3de8b973fde83f0e0de8292f4de635fcdde50faa1de2863bfde1e15cfde1a2cf5de096a95dddf66b8ddc88c2cdda7b50cdd8c6fafdd759a20dd749ccbdd6ea5dadd5f9754dd5876b7dd4a099fdd191330dcd3cf97dca5f28adca588b8dca10135
  | 7, 36 => 0xe824142ae8100a01e80056d4e7ff7344e7e61875e7e545a2e7e1bd1ee7bf7392e7aefbcee7ab016fe7962871e776ca17e776c717e772088ce74bdd42e73c13c8e6f6c964e6750898e668c321e619fd63e603d098e602ac70e5fdd998e5eb0704e5d3c32de5d309aae5abbc3ae580e850e54b256de53031e4e4fa7372e4d7559fe4cb9d88e4b06ecde4ae3a4ae4951a20e491634be485ba91e482eb0ce441dd62e43165f4e42b15fce401dd14e3fec1e6e3fe676ce3f6a68ee3f062c0e3e8e48ce3e10bace3d9d697e3aa4360e3932ba4e36d6b55e36cade1e36622a8e353a926e329c42fe31ab5a9e316bd54e3136f0be2e37376e2e25028e2a5312be29b2344
  | 7, 37 => 0xeefdf988eec995ddeeb3e26feeaa9cb3ee9f484bee98a413ee5c41c7ee587d50ee232b98ee0f2c2aee0badebedd4fa86edbe51e7edbb4d49edb4ffc6edb1d2a7ed8889f2ed36b700ed22a832ed0991efece180a5ecd489f7ecb0f16cec953893ec6d7210ec59f56bec319ce4ec268c47ec1a55b1ebf694d3ebea2dceebdb1f48ebcdba36eba62559eba35667eb936030eb8a2c20eb7388ebeb693e5beb50b2f4eb4ed34ceb477ce2eb31f22aeb1ba777eaf3ab7dead446bdeab89a10eab87239ea9f905bea86bbddea4dbb54ea2c7e8ae9e44460e9d2a346e9cf2f0be9bcf800e96eb876e969a5c0e9615dc4e95de944e9061e23e8bdf12de8b96856e89db55b
  | 7, 38 => 0xf523895df4eb92e3f4d3bca8f4cad83af4b52652f4a87c20f494a606f48dc47df481db33f47c8197f47bcb1df4737d4cf4668ef8f43424c9f417d57ff40ddffff3e928d1f3ba0ee0f3897bc9f3709640f35e7998f345da00f3412ecff32ad085f2fa4a83f2ec0243f29d48ebf287ca2ff2669c4ff264f621f2536c16f25056e8f24d3e18f2467e6df2366f09f1fa5ccff1ee5b8bf1e0d0a8f1cc1a80f19ff405f19517eaf180fe26f16413b5f12a388cf0c94cbff0b3f493f0b3b958f0af8180f0a226bdf09c7637f0804fb8f0759afdf05a6807f008d9a9f007c874eff34a12efe4621aefd58197efc8a02fef728f91ef68ee2cef1f004cef189e53ef03871e
  | 7, 39 => 0xfbfa40a1fbb3eaeffb8189c6fb80c056fb7d8017fb7b65c8fb763187fb44f4a7fb3c0fc5fb1d43cffb1bc538fb10c087fb0291e7fafeb6b5facdb0a8fac0a2e2faa06856fa73d564fa6b5027fa0eb0fffa009b7ef9deadd5f9c1622cf9a492cff992519bf968ac25f9573119f95093e6f926833ff90fd2bdf906bdb1f905cab7f8f912c3f8dae737f8c94348f8c43025f8b26794f8aa079bf860be5ef85763bff7cd2e3af7bb82e7f7b57b24f7b1e8ddf7aedcd5f7ae3510f7a652a3f785e04af77e567bf771dbe4f766e720f75ce064f7481018f72cb833f6819ca5f5ef30d3f5c9ffdaf5aa601df59009adf574474bf55cc17ef55246cef5353541f5240c81
  | 7, 40 => 0xffef333fffe836c7ffd52eb8ffcd14e3ffaaea1cff76e918ff6babe3ff27f417ff1faa50ff0e5f39fefc7330fed01455fecccd56fecbb93dfec60661feb05e48fe9888c1fe8e9fb3fe50734cfe4ead68fe4df67ffe445f51fe4369e0fe3e28e3fdfcc605fdd7a6affdb3b671fd9c6aa0fd942647fd75bc15fd5d2f32fd3d5f87fd3b8b21fcd81474fcd36892fcc3a50afcb365c7fc86c718fc868856fc792c06fc5b1017fc5978d2fc34924e
  | 8, 0 => 0xa7c280e0a7b81a90a79ceff0a7084620a6e173a0a39349c0a332f510a1fa6d609eeb98e09de22d109d68ccf09c00ece09bf261d09b19a35095975070958a75709362f25090539cd08f35af2089092cb085d45d50833f08108132e7707db97c807c4f17b078c2302074f616d074f5184072f7f9a072b442106eb5efe069910f8068a022606313f630611f02b05dedabf05576b580542e9eb05133d1404f0cf2c04d9263804c0635404782a160449746d03b7b653039fa6b50335e21d030b9f2e02c61e3b02aad2c5029f3d0302364b0c022591170207384501dbcf08012c952501203cb5011ae94c00ddf2a300cfb35b0028e6e600274461002734cd000825aa
  | 8, 1 => 0x15c9f8f41566e6f21526407d14e4c63814a557e01472a59a14577e26143b447a13f1825713e03d4013d5d67113b9b2991398ef501383d228137f559c13741cbf133beb4813172ba712dcf80212afea6012859ef0127e0843120d0f3e1203cd3d12034bf411f56dd811f2fca411aa665d11a74fbc1134d98b1133706110fb98ac10cf47f7100673930fd78a7a0fccaf800fc3b1df0f597a970f3fa5900f3ad1d20f3808bd0f0eb80d0ebf39420ebc67fb0e0815b50dcb36fc0dadfa5a0d82bce40d3268a60d1f0d050ce9471e0ca67d530c96cc030c8c6ab90c773f860c5d09e50c51f0e90c0d30c80bfe0a830bec28f30b0609310adca4e30ab35a530a944c7d
  | 8, 2 => 0x23c8f7f1237cdf7523771c9923511c7e2337f35b22a83ace227957f72276c645224ab559224177ba2192b39b21746136216a7a5e211ed87820fe59dd20e76f1520e0c95520d53b2f20d44a15209f6777207f55312073dbac20413c611f7a0c981f6c42e51f598dcd1f3737ef1f233dd11f1de2f31ec5cdd51e6c691a1dedaf2f1d6cc1251d29cf891d12c60c1cf51ab41cca14431cb620801c4f9d401c4397801c429a3b1bfa5e071b7a5e6c1b5837d81b23c1681afe2ed51acd78dd1ac0a6871a8a871e1a69146e19d9378519cec22119adf713194af0fa191da05119056fde18d249fc17d0b1b817beeb92179e92531795e897168f19c1165c071915ecdf7b
  | 8, 3 => 0x2ed6cecf2ecb0af82eaf12402e8161812e5e87332e5ad0f42e4d59812de250752dc2dfc42d9c2f0a2d964cd22d85324f2d616a342d0125432c6412602c54b4db2c1b908a2c07c3d52b7606152b745f432b6edaf12b61d0852b57d14a2b1fd4852adb030f2a92cbe42a7f57d22a709c152a4383fa2a23fcd82a134ad929cf964b29c1469029bd37e2299e18fb2993b03c294880552946da27292cd5a028e43b1e28d33cda28c93b4a2877513827b71d74279ef9052795f4ba277001772651bd6226404a90263c19f42629e4ba2617efd52603f20d25c7729b258b0893254a64ef252c39f925050bbd24bbdf5924582c842417f12f2406283b23d66c0123d4433c
  | 8, 4 => 0x3a5d6d8d39def1f939b9f00639b588833969f3d63958a0f3394fb8b4394f0793392c4c5d38e1339038b59803386f3fd637db8c59379bce51378e462f37839df33758d8c136c21e2336b8da2f36703f8936652eb036650291362d840b360b263135d682b235c8138a35a63ddb3539ee0d351f28e7351a71ab3517af4535099d5034fd8f9434fa3e9534f2412834ee810e346df122343d60ba3415ef49340a2dc333c660013380ffa732f7a62632ebe77732d3b4783281b02f326090e23242a89b321af5983211bcff31e4c1ee31caa44b31b1172131a90883316461b0315b8c383157935130f8a76830ef0df930be63352fd2b83c2f407caf2efa42272ee48080
  | 8, 5 => 0x44a1f912446905d64464ac9d4424224d43ef3faf43ce3f714328eb01431145a443007ac442a966054273a13c426ce24242315488422334834210a9cf41f729fd41dca50e41bedf3841a5e610416b83fa41579f7d4129e34b4127055141082a1640fbaa5140bb737440656172404f1c0b404bf1993ff68f7c3f6bf1183f3c68383f236fb03f22939f3f2081f13eeef4383ea9d6383e95daab3e8e344a3e70b6583e26646d3e050c1e3de0fba83dd5d1c13dc259163d79f0be3d5b38783d4653de3d421e443d156d413cecc7523ceb48163cd658e83c9cdd8f3c82caf53c5a87423c5548163c1a0eb13bef7fd43b7a38d33b6409d33ac240543ab903833a93fdb6
  | 8, 6 => 0x5259d3f6520cb61851e8ca4851b693ab5169f3c25146eedb50cbe8454fd860234fd5168d4fb656414f47666b4f3dc68f4f23b3f54ef8d9b44ea4dd984d8b8bdc4d654bd94d625a1e4d1f0d0a4d0926484c976bcf4c3413564c197ce34beff0934b8bd0864b7de2204b68370a4a3e1242498946894982a83a4979bcf2493fdda9490f85aa48c49ed04881287348729a87485d335648262bfc4824f9f147aa8650479eb2bf4763d512475dbbe84747e7a84745eed14732c7a147311ff74729fcca4719203d46f7d7e646a7880d467d24f346710d20466ebc01465f8381462e36a1460f7327455d472e4553225e455186bb454ab35b451c491b44fac76444cc3312
  | 8, 7 => 0x5e7a48b85e76f40d5e46c38d5e10b92b5dfdfb1f5df314645dd1ec855d2251fb5d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c84385a5c5f392f5c5a729c5c4f4d0e5c2887bf5c09abb45c0969285b642e405b4e31865b104e755b03cc9f5abc8ed05ab1743c5a659f515a3189ca5a07587a59e10fc7598a107858d9d41758afec955843cc14583fe4dd582c6ced582b812f57fe302e57897d185709eed657071c3856f6dacc56e8bb2356cab36256bc14ea5627727b55ca6f1f55b0691a55802c59555817c955432b3055229a3554faa4b654b439e8547a381d53af9a6d53a138d5536d36bc52f4ce4052d9dbb352c743405288adbf52877815526dcb4f
  | 8, 8 => 0x698745fb696c7d4d6905f1de68cac957689a8b93686b79bd6865a0126810f87c67fd978d67d1ec9567c38335679d2e7c670c27f966a00faf66963696668492776633c4bb661c891c65a9e55465a3f96a659bd6d4658d4dec6589e6d0657e3cb1653f8376650d0185648b31c7642c250c640b0b2163edca6b63e0daa363ce40ab638ebfe4637cf86f632cf89862e4a8246256236e623d59bb61ea5a3f61c4ca0961aab76f619d587e61705634615fcb716151ec7461437d3a611f4c95610435b360de9ed7606bdc576067bfc35ffebdc45fe8db155fd157055faa0f485f42f66a5f0aed525f0070025efc72495ee1b02f5ed814615ecd2f0b5ec4e5225e7a7074
  | 8, 9 => 0x73c806ee739aba4d72f0848b72de8bd972973ea37265fc27724be98d723112c2722f1a6071ed8a39716e180b712eded37124643070c409cc709f29e0709007b3706ee5426ffb47d66ff842d26fe72bac6fe334a96fc605806f18262b6efb5b9c6ecdba586ecbe70b6e9f6f316e99fac66e6463096def1a866ddf9bf86ddf391b6dc9ac696db8b9526db13d6a6d9071996d9049156d7021b16ce1db266ccba2d86caaddd26c7230226c6fb5386c3fb0cc6c2af9786c21c35c6be756ea6be59fe46bdfc9916bd100ab6bc50eb06ba28d866b6945db6ad2bbe86aad1ab56aa615616a865dcd6a43e06669dfb63469b0504269a020e9699823836992b6f76990f250
  | 8, 10 => 0x7be224367be06ce07bc5fc4b7ba151157b71e4607b6994847b560a617b4f81ea7b34b1e67b2665c67b0689127b0410d47ae5581c7a915ed17a7d51517a73dcc57a72d5957a4dbe1a7a4a86af7a32246e7a0189a879eed83c79eac4a479e4cdcf796de2c779413ee2790c87ae78bbf1df789c2ad678684b4e781bbe88781b5a2d7801612177b1e1af7761408c775fe21d7703944876f5200b76ce8273769239d876808453767fbeac7656ba3b763302ef7610422375ae762f75a33844757c98e975799391756a51b37546e97a7506df3b75001a6b74b531aa749a9120744b2fc67433b9e77432ac4a741914da73f5bfea73f2d57473ed845973d8428573d65445
  | 8, 11 => 0x87d44ae6878f7c00878bfb77873abcfc873a781286df1b5f869920c38679d8ee863e8dca85e9baae85a5fba685618e7785096e7584a4eb09848e733984833e2e84554d618429fe2383f51b858379858d8338b34d8335bccb8319792382fcaaae82d244e082bdd06b82af41db82912c53826e74648245fc6c81c436db81a96b4a81825f168160916380f8674380bf2f29808328c380761e00805cdfa18059a252802bb5fe800163fe7fe33ba27fdacc907fd0a08c7f4e6f717f3218677f07cb617eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e1a41d17ddf8e827dbe67387d7af2fe7cd1c3137c64df8a7c5b23ec7c5139427c29ac4f7bf5a68f7be7163e
  | 8, 12 => 0x9422854893ef512a93ed392e93b4f316936e5d7d92e0a5cc92b76c1d925f47ca924c0e4492271bc392251e769223913491b43b41916cbbed913ca0a89117501e90e1f93d90ca03d590bff9e990bdf75290bb5efa904481bd9016997d8fd5b8278f9c8d7d8f7e85b78f532f108f07ff298f0439188ed83cbc8ebfc4d98e70a8f48e51afca8dbb17a38d8d8c8c8d7d2b808d7050208cf9d90f8cf5db518ca08ee28c39ef2c8bfe1f158bf9ac1f8bd8affb8bd5dd3d8b44b64e8b313f378af104c38aebb8cd8addefd28abc432d8a80765f8a59084f8a31c07589b41fc0897f98c8896c6154891d8b73890a1709890870db88f3d1a288d9bf08887fc3178836d176
  | 8, 13 => 0xa0cdf1f5a0580e3aa02f27bea01ea3699fe86e8d9fdffdca9f796eda9f7083209f665d639ed6f20d9ea809f79e7fde839e6b37349e57715f9e3da5289e37d6e39e2ebeaa9ddc40279d9b0b2d9d99e6009d88b8ae9d7dd3be9d74f3089d5b548d9d4346a79d31aa1e9d1ccf2c9cc887c49c702a6a9c2db8489c0081ff9bdba5659b2729919af4a6149ac5a49b9a74c3bf9a6fb1559a24df759a1ae87b99f3538199e605dd99a889eb9980045f99601a5b99563c299953801d98a02c33988a940b9856c76d980b9786973ed5bb971b78fa971b0b0c971576b396bfd52d95f6170295beaa3695b644f095a5e4029575775e956f33f79535e3b294ba15be94964da3
  | 8, 14 => 0xac6a2aeaac0707d9ac040c56ac03c689abd6dc81aba938e9aba72f48ab8d39dcab8343f3ab658904ab623f55ab5143c1ab24231eaaab0016aa913bfaaa8f5ebaaa83b7faaa179779a9dcb0daa9167427a90c755aa8b166afa8a06769a87d0737a854886da850758ba8249728a7d86a90a7d6ccb2a7b6a8d1a7b45779a7a52599a787170ba7451c10a7325707a729c84aa6c36e48a69ea38aa676e48fa641cd3da624e046a6132c8fa5e1048ba5b90342a5979a20a595d4a4a54897d8a51d260fa5131d6fa503ab16a4b1058ea4219285a3bc95ada390573ea381d7eaa2dc573ea2856c09a2801d8da22ad984a1f93924a1dd5d1fa1798e48a1227608a11191f4
  | 8, 15 => 0xba6412eaba5dd02cba193071ba0fad65b94a71c2b917cd8fb91526ddb8d96746b8acea46b8a6039ab883a0bab87c35b6b873dd03b7f3667ab77b7096b777c4cfb74b13ccb7304f88b6e81122b6c6f64cb6b87180b6ad522db6074455b5f3d32ab54ee1f2b5416367b4bc9425b428e0a8b3a73663b398956eb36f1e86b359fd8cb34f9867b3491b5db3294770b2eae545b29d1a79b2840b19b270e6dfb21132e4b1b9b89cb1835a13b12b8a76b0ba412eb07988ffb074c118afe6373aafb0ccd5af262ccdaf22ab5caf18598aaedf1bd4aed3962eae42d19aae320383ae13f666adeac070ade478c5adb40031ada8e087ad3efc7bacd12ef0ac905a35ac857047
  | 8, 16 => 0xc56e85b2c4fea445c4c3a943c4724e40c439c78cc401c7bcc3cac511c3c94e1ec397ce49c35c2706c33e8f23c31a71ffc2f82f95c28895cfc25b793ec24ca125c24a4dcbc24687fbc23db30dc2054b3fc1c961a3c1c7c6d9c1a17268c1905420c1666d39c1162fb5c0b1d38bc0847af0c05ae385c01f313fc007f3c7bffa6377bf932072bf92edb9bf344d4bbf043721be91cc00be9151c1be46a967be447e4cbe3cff8dbe33af47be137c31bdadf2e6bd919daabd803bb0bd29a123bceb6dddbcb2b5c1bca839f7bca76cc7bc61b383bc493651bc2f8825bbec2fc5bbe65413bb73ec4ebb57e24fbb4b2d4bbaf6b536bad4500ebac7e909ba84f501ba7e2584
  | 8, 17 => 0xd134612bd12c9509d0cad57cd0c5d5bfd0a58c92d0a04b2ccfe6e6c3cfe6bf07cf7e006acf2bfc21cf1e1ca8cee4c0d7ce88a557cdfdc547cdaa8891cd75390ecd3d5fe9cd2c68a3cd221a8ccd087d4bccf611f9ccc2315bccaea0ebcca371dacbf8a2e1cbc2a3a1cba16045cb9ed109cb644391cb56f0a8cb4cccc0cb0bf4d2caff024acaea6e3dcacc134fcaada87dcaa8a944ca6f605dca61dc07ca247a61c9eba3e0c9c5b1c5c9723d2ac95ae30ec93813c2c8f9ad78c8df9adec88e04d1c8200e9bc8056c20c7d6cdfec7b2b977c7a1eb60c78ef939c74fc98cc749d4ecc6d9260ec665ab70c65c11b6c5d12534c5abd77cc5abd254c57e8c6bc577fa23
  | 8, 18 => 0xdd836026dd82e64bdd4e61d9dd2676c2dcdb46dbdcae7700dc73032bdc400327db9cc1d4db9571fcdb8792ffdb22e5a3db1f1e4fdb1011a3dac79d07da67937eda3e4308da3bba91d980a4dad965f631d96314cbd92f797bd909a4cbd902d596d8bf007fd8a058a1d866e599d85ec19bd76b586dd7575791d744e4e4d7202886d70629ebd6d9413cd6901927d64c5e49d5a17579d57b2f68d5785759d56e1b5dd54d50f2d513ef94d513864bd4f48d21d4e71ac7d4a765cad4950c5cd46d5c29d4029aa7d3803890d3360f72d3261dd9d303e22ad2ef6187d2ef3c3dd2e7ae7fd2cc32a8d292fa8ed258d557d2239776d220727dd2093797d18f0176d170931f
  | 8, 19 => 0xe98519f3e955a311e90c618ae8b74285e8a34a82e815afe5e7b46f4be7ab016fe7a23e5ee7919837e7484ecae6c9add1e6b6c017e682d354e646e807e642a797e60659a2e5e6e061e5d309aae5b9d19ce5b3348ae59bb07ae548998ee5439b84e4fa4eb6e4f1973be4ee52bee48b24f7e3e7eb29e3db6be9e39c45fae3693597e2b31bb3e2699555e24d3f82e2079320e1daa23be1b418c1e18cd7c5e17f6a1ee145aa89e11b01c6e079795be052c65fe02ff8c6dffc3c88dff6d8e6dfdc66f4dfdbee33df995cf2df7e4a35df752a01df632782df4c7c1bdf333469df3041e7deea97d0ded08536dec9a6b6de635fcdde2863bfde2301cdde1a2cf5ddcd7784
  | 8, 20 => 0xf60d202bf5fca222f5d284e5f5c820e0f589f083f50052a3f4ea3e47f4e5aef1f4c26ffbf4a87c20f43ab31cf42ebc7ef42190f3f412b20ef3f7ad9df3481209f2d80fa1f2d2750bf2cdd8a2f2b86089f29d48ebf2806609f2721ab8f2301733f1b3c92ff19e7e90f16dda4df1585dc2f1551f9cf11ca230f0fd7c3cf0fa02bdf0cb414af0ca0198f0c94cbff09d6ea6f09436ceeffe5403efced22eef8f5aa1ef83ac5cef602a22ef56e089ef463ff4eec995ddee9ef714ee7ae469ee43f5cfedd61869edaebc5ded87fde6ed4cb68ced407379ec4d3744ec49cb77ec02065ceb9a0147eb937f53eb6e52dfeb693e5be9c11186e9b0e5b2e9ac4e8ae98d012e
  | 8, 21 => 0xffdd1f43ffdc5800ff6babe3ff4ee851ff42f187ff27f417ff1600c5fea82cddfe9888c1fe4a5a22fe1aa226fe02d276fdcbb131fdae81a5fd22c8dffcfd74c7fcd07d12fc959272fc481500fc1715cdfbd7cab9fbb7c077fbb07c3ffba678c4fb8c9ad2fb7f6cb6fb692170fb443382faea3f8cfad91c3efa8ae9a3fa3b72c5fa15893bf9cf5244f98822def9305a69f886cad6f8213c27f7e6f7f4f7cd2e3af7984b9cf7705476f7022c30f6ba45b7f6b1a46cf65a6128f65271f2f649ea54
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd8e70a8f485e9baae7be7163e7b9511f56aa615616992b6f763e0daa35e7a48b85c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f71acd78dd19d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ffff0000ffff0000ffffffffffffffff0000000000000000cc00cc00cc00cc00cc000000cc000000aa00aa00aa00aa00aa00aa00aa00aa00ffffffff00000000ffffffff00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ee00ee00cc00cc00ee00aa00cc000000ffff0000ffff00000000000000000000
  | 0, 1 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaff00ff00ff00ff00ff00ff00ff00ff00ffffaaaa00000000eeeeaaaa00000000ffff0000ffff0000cccc0000cccc0000cccccccccccccccc0000000000000000ffffaaaaffff0000ffffaaaaffff0000ffff000000000000ffff000000000000ee00ee00cc00cc00ee00ee00cc00cc00
  | 0, 2 => 0xffffaaaa00000000ffffaaaa00000000ff00f000ff00f000f000f000f000f000cccccccccccccccccccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cc00cc00cc00cc000000000000000000cc000000cc000000cc000000cc000000ffffcc00ffffcc000000000000000000f000f000f000f000f000f000f000f000
  | 0, 3 => 0xf000f000f000f000f000f00000000000cc00cc00cc00cc00cc00cc0000000000ffffffff000000000000000000000000ffff0000ffff0000cc000000cc000000cc00c000cc00c000c000c000c000c000aa00a000aa00a000a000a000a000a000e0e0e0e0e0e0e0e0e0e0a0a0e0e0a0a0eeeeeeeecccccccceeeeaaaacccc0000
  | 0, 4 => 0xcccccccccc00cc00cccccccccc00cc00fffff00000000000fffff00000000000ffff0000cc000000ffff0000cc000000cc00cc00cc00cc00cc00cc00cc00cc00ee00ee00ee00ee00ee00aa00ee00aa00aa00aa00aa00aa00aa00aa0000000000ccccccccccccccccccccccccccccccccaaaaaaaa00000000aaaaaaaa00000000
  | 0, 5 => 0x55ff55ff55ff55ff55ff55ff55ff55ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0000ff000000ffff0000ff000000ff00ff00cc00cc00ff00ff00cc00cc00e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0cccccccccccccccc8888888888888888ccccc0c0ccccc0c0ccccc0c0ccccc0c00000000000000000ffffffffffffffff
  | 0, 6 => 0x88888888888888888888888888888888ffffffffffffffffffffffff00000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff00000000000000ffff0000ffff0000ffff0000fffff0f00000f0f00000f0f00000f0f00000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0fffff0f0fffff0f00000000000000000
  | 0, 7 => 0x55555555555555555555555555555555ff00ff00ff00ff000000000000000000cc33cc33cc33cc33cc33cc33cc33cc33cc88cc88cc00cc00cc88cc88cc00cc00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a000000000ffffffff00000000ffffffffffffffffcc00cc000000000000000000ee00ee00ee00ee00ee00ee00ee00ee00
  | 0, 8 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0a080a080a080a080a080a080a080a08055555555ffffffff55555555ffffffffcc00cccccc00cccccc00cccccc00ccccffffcccccccccccc0000000000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffffffffff00ff000000000000000000ffffffff00000000ff00ff0000000000
  | 0, 9 => 0xccccc0c0ccccc0c0c0c0c0c0c0c0c0c0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0fc00fc00fc00fc00fc00fc00fc00fc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c033333333cccccccc33333333ccccccccee00ee00ee00ee00aa00aa00aa00aa0055ff55ffffffffff55ff55ffffffffffaf00af00af00af00af00af00af00af00
  | 0, 10 => 0xffffffffcccccccc0000000000000000a800a800a800a800a800a800a800a800aa88aa88aa00aa00aa88aa88aa00aa00ffff0000ffff0000c0c00000c0c00000ffffffffffffffffffff0000ffff0000cc88cc88cc88cc88cc88cc88cc88cc88aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffcc00ffffcc00ffffcc00ffffcc00
  | 0, 11 => 0xffffff00ffffff000000000000000000ffffa000ffffa000ffffa000ffffa000a000a000a000a000a000a000a000a000aaaaaaaaaa00aa00aaaaaaaaaa00aa00ffff0000ffff0000ff000000ff000000ffffffff00000000f0f0f0f000000000ff00ff00ff00ff00f000f000f000f000f0f0f0f0f0f0f0f00000000000000000
  | 0, 12 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa000ff00ff00ff00ff00ff00ff00ff00ff0ff00ff0000000000ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f000000000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaaaaaaa00aaaaaa00aa00aa00aa00aa00ffffffff00000000cccccccc0000000033ff33ff33ff33ff33ff33ff33ff33ff
  | 0, 13 => 0xff00ff00ff00ff00ff00ff00ff00ffffffccccffffcccc00000000000000000fff0fff0fff0fff0fff0fff0fff0fffcccccccccccccccccccccccc0000000033773377337733773377337733773377a0a0a0a000000000a0a0a0a000000000ec00ec00ec00ec00ec00ec00ec00ec00ff000000ff000000ff000000ff000000
  | 0, 14 => 0xaa88aa8800000000aa88aa8800000000fffff0f000000000f0f0f0f000000000ff00ff0000ff00ffff00ff0000ff00fff000f000ff00f000f000f000ff00f000aaaaaaaa88008800aaaaaaaa88008800fc00f000fc00f000f000f000f000f00033333333333333333333333333333333ff00aa00ff00aa00aa00aa00aa00aa00
  | 0, 15 => 0xaa00aa00aaaaaaaaaa00aa00aaaaaaaa00000000ffffffffffffffffffffffffe000e000c000c000e000e000c000c000ffffffffcc00cc00ffffffff00000000eeeeeeeecccccccceeeeeeeecccccccc50005000500050005000500050005000cccc8888cccc8888cccc8888cccc8888f0f0f0f000000000f0f0f0f000000000
  | 1, 0 => 0xccc0ccc0ccc0ccc0cc00cc00cc00cc00aa00aa00ff00ff00aa00aa00ff00ff00f080f080f080f080f080f080f080f080ccccccccccccccccc0c00000c0c00000cc00cc00cc00cc00c000c000c000c000aa00aa00aa00aa00a000a000a000a000fffff0f000000000fffff0f000000000ffffaaaaffffaaaaeeeeaaaaeeeeaaaa
  | 1, 1 => 0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffffff0000000000ffffff0000000000f0f0f0f0f000f000f0f0f0f0f000f000aa88aa88aa88aa88aa88aa88aa88aa88aaaaaaaaaaaaaaaaaaaaaaaa00000000cccccc00cc00cc00cccccc00cc00cc00cc00c000cc00c000cc00c000cc00c0003333ffff3333ffff3333ffff3333ffff
  | 1, 2 => 0xc000c000c000c000c000c000c000c0003333cccc3333cccc3333cccc3333ccccf0c0f0c0f0c0f0c0f000f000f000f000ffff0000ff000000ffff000000000000ff00ff00ff00ff00ff000000ff000000cc80cc80cc80cc80cc80cc80cc80cc80aa00aa0000000000aa00aa0000000000ffffff00ff00ff000000000000000000
  | 1, 3 => 0xeeaaeeaacc00cc00eeaaeeaacc00cc00ffffc0c0ffffc0c0000000000000000050f050f050f050f050f050f050f050f0aa55aa55aa55aa55aa55aa55aa55aa55ffff0000ffff0000f0000000f0000000aa88aa00aa88aa00aa88aa00aa88aa00ff00f000ff00f000ff00f000ff00f000ffff0000ffff0000f0f00000f0f00000
  | 1, 4 => 0xaaaaaaaaaaaaaaaaa000a000a000a000ffff0000ffff00000000ffff0000fffffffffffff000f000fffffffff000f000f000f00000000000f000f00000000000cccccccc00000000cccccccc00000000ffff0000ff000000ff000000ff000000f0c0f0c0f000f000f0c0f0c0f000f000ffffffffaaaaaaaaffffffffaaaaaaaa
  | 1, 5 => 0xff00ff00ff000000ff00ff00ff000000aa00aa00aa000000aa00aa00aa000000ffffaaaa00000000aaaaaaaa00000000f0f0f000f0f0f000f0f0f000f0f0f00055005500550055005500550055005500aaffaaffaaffaaffaaffaaffaaffaaffaa00aa00ffffffffaa00aa00ffffffff0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0
  | 1, 6 => 0xafffafffafffafffafffafffafffafffffffaa00ffffaa00aa00aa00aa00aa00aaaaaaaaa000a000aaaaaaaaa000a000cccccc00cccccc00cccccc00cccccc00a888a888a888a888a888a888a888a888fffffffffff0fff00000000000000000ffffffffff00ff00ffffffff0000000050505050505050505050505050505050
  | 1, 7 => 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0f3333333333333333ffffffffffffffff11ff11ff33ff33ff11ff11ff33ff33ffffff0000cccc0000cccc0000cccc0000ececececececececa0a0a0a0a0a0a0a0cccccccccccccccccc00cc00cc00cc00ffff0000cccc0000ffff0000cccc0000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 1, 8 => 0xccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c0ffffaaaaffff0000aaaaaaaa00000000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa0000ffff0000ffff3333ffff3333ffff3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3fccccccccccc0ccc0ccccccccccc0ccc0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a000ff00ff00ff00ffff00ff00ff00ff00
  | 1, 9 => 0xe0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c000000000ffffffffffffffff00000000ffff0000ffff0000aaaa0000aaaa0000f00ff00ff00ff00ff00ff00ff00ff00fffff0000ffff0000cccc000000000000eeccaa00eeccaa00eeccaa00eeccaa00a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8aa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
  | 1, 10 => 0xffffffffffff0000ffffffffffff0000aaaaa000aaaaa000aaaaa000aaaaa00055ff55ff0000000055ff55ff00000000ccccccccccccccccc0c0c0c0c0c0c0c0ffffff0000000000ff00ff000000000055555555000000005555555500000000aa00aa00a000a000aa00aa00a000a000ffffeeeeffffeeeeaaaaaaaaaaaaaaaa
  | 1, 11 => 0xcc00cc00cc00cc00cccccccccccccccccccccc00cccccc00cccc0000cccc0000e0e0e0e0c0c0c0c0e0e0e0e0c0c0c0c0ffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000000000f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3faaaaaaaa55555555aaaaaaaa55555555fffff0f0fffff0f0f0f0f0f0f0f0f0f0
  | 1, 12 => 0xfffff000fffff000f000f000f000f000aaffaaff00ff00ffaaffaaff00ff00ffffffaa0000000000ffffaa0000000000e000e000e000e000e000e000e000e0000000ffffffff00000000ffffffff0000eeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaa0000333300003333ffffffffffffffffaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
  | 1, 13 => 0xffffffffffffffffaaaaaaaa00000000ff00ff00ff00ff00f000f00000000000aa80aa80aa80aa80aa80aa80aa80aa80ffffffffff000000ffffffffff00000000000000ffffffff00ff00ffffffffffcccc3333cccc3333cccc3333cccc3333aa00a000aa00a000aa00a000aa00a000f0c0f0c0c0c0c0c0f0c0f0c0c0c0c0c0
  | 1, 14 => 0xececa0a0ececa0a0ececa0a0ececa0a0fffffffffffffffff000f000f000f000f000f000f000f0000000000000000000f0f0f0f0c000c000f0f0f0f0c000c000ee00aa00ee00aa00ee00aa00ee00aa00cccccccccc00cc00cccccccc0000000011ff11ff11ff11ff11ff11ff11ff11ff5fff5fff5fff5fff5fff5fff5fff5fff
  | 1, 15 => 0x55775577557755775577557755775577aaaaaaaaffffffffaaaaaaaaffffffff3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3caa88aa8888888888aa88aa8888888888f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
  | 2, 0 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000aa00aa0088008800aa00aa0088008800fc00fc00fc00fc00f000f000f000f000f000f000f0f0f0f0f000f000f0f0f0f0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0f0f0f0f0f0f0f0f0f000f000f000f000faaafaaafaaafaaafaaafaaafaaafaaa333f333f333f333f333f333f333f333f
  | 2, 1 => 0xccc0ccc0cc00cc00ccc0ccc0cc00cc00ffffaaaaffffaaaaaaaaaaaaaaaaaaaaeeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaa00ff00ff00ff00ff00ff00ffffffffffffffffff00000000f000f00000000000eeeeeeeeeeeeeeeeeeeeaaaaeeeeaaaaffffffffffffffffcc00cc00cc00cc00fffffffff0f0f0f0fffffffff0f0f0f0
  | 2, 2 => 0xfa00fa00fa00fa00fa00fa00fa00fa00af0faf0faf0faf0faf0faf0faf0faf0ffc00fc00cc00cc00fc00fc00cc00cc00f0fff0fff0fff0fff0fff0fff0fff0ff0000000000ff00fffffffffffffffffff0f0f000f0f0f000f000f000f000f000ffffaaaaffffaaaaffffaaaaffffaaaaff00ff00cc00cc00ff00ff0000000000
  | 2, 3 => 0xff00ff00ff00ff0000ff00ff00ff00fffffff0f0fffff0f0fffff0f0fffff0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0afafafafafafafafafafafafafafafafcccccccccccccccc3333333333333333f0f0f0f0f0f0f0f0f0f00000f0f0000000ff00ffffffffff00ff00ffffffffffc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3
  | 2, 4 => 0xcccccccc33333333cccccccc333333330000ffff00ffffff0000ffff00ffffff3333333333333333cccccccccccccccceecceecceecceeccaa00aa00aa00aa0099999999999999999999999999999999ccc0cc00ccc0cc00ccc0cc00ccc0cc005f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5fa000a00000000000a000a00000000000
  | 2, 5 => 0xffffffffcc00cc00ffffffffcc00cc00cc00cc0000000000cc00cc0000000000f000f000c000c000f000f000c000c00000ffff0000ffff0000ffff0000ffff00aaaaaaaa88888888aaaaaaaa888888880f000f000f000f000f000f000f000f00eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa88008800880088008800880088008800
  | 2, 6 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa00cccccccccccccccccccc000000000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0faaaaaaaa00000000aa00aa000000000003ff03ff03ff03ff03ff03ff03ff03ffaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaaa0000aaaa0000aaaa0000aaaa000033cc33cc33cc33cc33cc33cc33cc33cc
  | 2, 7 => 0xff0fff00ff0fff0fff0fff0fff0fff3333333333ff33ff3333333333ff33fffffff000fffff0000000000000000000ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0aa88aa88aa88aa88aa00aa00aa00aa00cccccccccccccccccc000000cc000000ffffffff0000000000000000fffffffffffffffffffffffff0f0f0f0f0f0f0f0
  | 2, 8 => 0x5f005f005f005f005f005f005f005f0000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffeeee0000eeee0000eeee0000eeee0000eeeeeeee00000000eeeeeeee0000000055005500ff00ff0055005500ff00ff000f0ff0f00f0ff0f00f0ff0f00f0ff0f0a8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a0
  | 2, 9 => 0xffff0000ffffffff0000ffff000000ff00ff00ff00fffffffffffffffffff0c0f000f0c0f000f0c0f000f0c0f00033333333333333333333ffff3333ffffffff0000fff00000ffff0000fff000000000ffff0000fffffffffffffffffffffffff000fffff000fffff000fffff000f0000000f0000000f0000000f0000000
  | 2, 10 => 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaa0a0a0a0ffffffffa0a0a0a0ffffffffeeeeaaaacccc0000eeeeaaaacccc0000ccccc0c0ccccc0c0cccc0000cccc0000aaaa5555aaaa5555aaaa5555aaaa5555a0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffcccccccccc00cc00cc00cc00cc00cc00fc00f000fc00f000fc00f000fc00f000
  | 2, 11 => 0xcc88cc00cc88cc00cc88cc00cc88cc0033003300330033003300330033003300cccccccccccccccccccccc00cccccc00ffffffffff00ff00ffffffffff00ff00ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffff0000cccc0000ffff000000000000ffffffffffffffffff00ff00ff00ff00
  | 2, 12 => 0xccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc800000000ffff000000000000ffff0000ffffffaaffffffaa0000000000000000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0333333333333333333ff33ff33ff33ffafaaafaaafaaafaaafaaafaaafaaafaae0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a0cfcfcfcfcccccccccfcfcfcfcccccccc
  | 2, 13 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaaafafafafaaaaaaaaafafafafeeeeeeeeccccccccaaaaaaaa00000000ffffff00ff00ff00ffffff00ff00ff00a0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000f0f00000f0f0f0f0f0f0f0f0f0f0fff0fff0fff0fff0fff0fff0fff0fff0ccffccffccffccffccffccffccffccff
  | 2, 14 => 0x11115555111155551111555511115555ccccccccccccccccccccccccffffffffff00ff00ff00ff00cc00cc00cc00cc00aaffaaff00000000aaffaaff00000000ffaaffaaffaaffaaffaaffaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaffffccccffffccccffffccccffffccccf0f0f0f0f0f0f000f0f0f0f0f0f0f000
  | 2, 15 => 0xeeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0fffffffffffffffffffffff00ffffff00ffffff00ffffff00ffffffffffffffffcccccccc00000000ffffffffff00ff00ff00ff00ff00ff00cc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c555055505550555055505550555055500000ffff0000cccc0000ffff0000cccc
  | 3, 0 => 0xf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0333333333333333333333333ffffffff0000ffffffffffff0000fffffffffffff0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffccffccccccccccffccffccccccccccff0fff0fff00ff00ff0fff0fff00ff00aaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3f
  | 3, 1 => 0xf000f000f000f000f000f000f000f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222f0f0f000f000f000f0f0f000f000f000ececececececececececececececececa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 3, 2 => 0xffffffcc00000000ffffffcc00000000aaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeecccccccccccccccccccc8888cccc8888ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc0f0f0f0f0f0f0f0f0f0f0f0f00000000fafaaaaafafaaaaaaaaaaaaaaaaaaaaabbbbbbbb33333333bbbbbbbb33333333
  | 3, 3 => 0xffffff00ffffff00ffffff00ffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cfffff0f0ffff0000fffff0f0ffff0000ffffcccc00000000ffffcccc00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0f
  | 3, 4 => 0xffffa0a000000000ffffa0a000000000ffccffccffccffccffccffccffccffccffff0000ffff00ffffff0000ffff00ffaaffaaffaaffaaffaaaaaaaaaaaaaaaaffffccccffffccccffff0000ffff000000ff0fff00ff0fff00ff0fff00ff0ffffffffffffffff0f00000000000000000ffffffffccccccccffffffffcccccccc
  | 3, 5 => 0xf0f00000f0f00000f0f00000f0f050505050000000005050505000000000ff00ffffff00ffffff00ffffff00ffffffffffff00000000ffffff0000000000ccfcccfcccfcccfcccfcccfcccfcccfcffff0f0fffff0f0f0f0f0f0f0f0f0f0fffffffffccccccccccccccccccccccccf0a0f0a0f000f000f0a0f0a0f000f000
  | 3, 6 => 0xf0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f005050505050505050505050505050505ffff0000aaaa0000ffff0000aaaa0000ffffffffffffffffc0c0c0c0c0c0c0c0afafaaaaafafaaaaafafaaaaafafaaaaf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0f0f0fffff0f0fffff0f0fffff0f0ffff
  | 3, 7 => 0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fc0c0c0c0ccccccccc0c0c0c0ccccccccffffffffffffffffccccccccccccccccffffccccffffcccccccccccccccccccc0000ffff0000ff000000ffff0000ff00f000f0f0f000f0f0f000f0f0f000f0f0ff00aa00ff00aa00ff00aa00ff00aa00ffff0000ffff0000ff00000000000000
  | 3, 8 => 0xaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a000a000a000a000ffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff00000033333030333330303333303033333030f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0aa00aa00aa00aa00aaaaaaaaaaaaaaaa
  | 3, 9 => 0x55555555505050505555555550505050ff33ff33ff33ff33ff33ff33ff33ff33ccccccccccccccccccc0ccc0ccc0ccc0000000ff000000ffffffffffffffffffffffaa00ffffaa00ffffaa00ffffaa00fe00fe00fe00fe00fe00fe00fe00fe0000cc00cc00cc00cc00cc00cc00cc00ccf0fff0fff0fff0fff0f0f0f0f0f0f0f0
  | 3, 10 => 0xcccccccccccccccccc00cc0000000000000000000000000000ff00ff00ff00ffccccccc0ccccccc0ccccccc0ccccccc033333333333333333030303030303030f000f000ff00ff00f000f000ff00ff00fff00000fff00000fff00000fff00000f0f0f0f0f0f0f0f0f000f0000000000011111111111111111111111111111111
  | 3, 11 => 0xf3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0aaffaaaaaaffaaaaaaffaaaaaaffaaaaeecceecceecceecceecceecceecceeccccccccccccccccccccccccccc0c0c0c01f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f00aa00aa00aa00aa00aa00aa00aa00aa
  | 3, 12 => 0xf0faf0faf0faf0faf0faf0faf0faf0faffffaaaaffffaaaa000000000000000055555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa55555555550055005555555555005500f0f0f0f0c0c0c0c0f0f0f0f0000000000000000000ff00ff0000000000ff00ff00005555000055550000555500005555
  | 3, 13 => 0x3030303030303030303030303030303ff00fa00ff00fa00ff00fa00ff00fa00fcccfcccfcccfcccfcccfcccfcccfcccccccccccccccccccccccffffccccffffccccc000ccccc000ccccc000ccccc000ffffffff00ff00ffffffffff00ff00ffffff0000ffff0000ffffaaaaffffaaaa00ff00ff0000000000ff00ff00000000
  | 3, 14 => 0xffff0000ffaa0000ffff0000ffaa0000ccccccccccccccccc8c8c8c8c8c8c8c8fffffafa00000000fffffafa00000000fffffcfc00000000fffffcfc00000000fcfcfcfcccccccccfcfcfcfccccccccc00ff00f000ff00f000ff00f000ff00f000005555000055555555555555555555e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0
  | 3, 15 => 0xeeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaa00ff00ff00ff00ff0fff0fff0fff0fffccccccccccccc0c0ccccccccccccc0c0aaaaaaaaaaaaaaaaaaffaaffaaffaafffff0fff0fff0fff00000000000000000ffffffff0000ffffffffffff0000ffff55005500000000005500550000000000f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1
  | 4, 0 => 0xffffffffffaaffaa0000000000000000ffff0000ffff0000ffff0000aaaa0000ffffffffffffffffcccc0000cccc0000a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0cccccfcfcccccfcfcccccfcfcccccfcfffff0000ffffffffffff0000fffffffffffffffff0f0f0f00000000000000000f0f0f0f0f000f000f0f0f0f000000000
  | 4, 1 => 0xf030f030f030f030f030f030f030f030ccffccffccffccffccccccccccccccccffffffff00000000ffff0000000000000000ffff000000000000ffff00000000f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ccccccccccffccffccccccccccffccffa0a0a000a0a0a000a0a0a000a0a0a00000000000000000005555555555555555
  | 4, 2 => 0x3333000033330000333300003333ff0fff0fff0fff0fff0fff0fff0fff0feaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaaf0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a0fffffff000000000fffffff000000000ffccffccff00ff00ffccffccff00ff00ffff0000ffff0000fcfc0000fcfc0000f0f0f0f00000f0f0f0f0f0f00000f0f0
  | 4, 3 => 0xff00ff00fc00fc00ff00ff00fc00fc00fffffffffffffffff0f00000f0f00000fff0fff0fff0fff0f0f0f0f0f0f0f0f0cccccccccccccccccccccccc88888888a0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaacccccccccccccccccc88cc88cc88cc88ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000
  | 4, 4 => 0xffff0000ffff0000ffff0000cccc0000ff00ff00ff00ff00ffffffffffffffffafafafafafafafafaaaaaaaaaaaaaaaaaaaaaa0000000000aaaaaa0000000000ccffccffccccccccccffccffccccccccaaaaafafaaaaafafaaaaafafaaaaafaf3333330033333300333333003333330000fc00fc00fc00fc00fc00fc00fc00fc
  | 4, 5 => 0xff00ff00ff00ff00ee00ee00ee00ee0000000000000000003333333333333333fff0fff0ff00ff00fff0fff0ff00ff00aaaaaaaa22222222aaaaaaaa22222222a0a0a0a0a000a000a0a0a0a0a000a000ffff0000ffff0000f0f0000000000000ffaaffaaff00ff00ffaaffaaff00ff00aaaaaaaabbbbbbbbaaaaaaaabbbbbbbb
  | 4, 6 => 0xffffffff00000000ffccffcc00000000fffff0f0f0f0f0f0fffff0f0f0f0f0f0eeeeeeeeeeeeeeee0000000000000000ffffeeeeffffeeee0000000000000000afafafafffffffffafafafafffffffffffffffffeeeeeeee0000000000000000a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaffffffffccccccccffffffff00000000
  | 4, 7 => 0xf0f0f0f0f0f0f0f0f0f0f000f0f0f000cccccccccccccc00cccccccccccccc00ffffff00ffffff00ffff0000ffff0000afafafafaaaaaaaaafafafafaaaaaaaaafafafaf0f0f0f0fafafafaf0f0f0f0ff0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffff3333ffff3333ffff3333ffff333333330000333300003333000033330000
  | 4, 8 => 0xff000000ff000000ff000000ff00cc00cc00cccccccccc00cc00ccccccccf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ff11ff11ff11ff11ff11ff11ff11ff110f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a00000000ff00ff0000000000ff00ff00ffff0000eeee0000ffff0000eeee0000aaaaaaaa0000aaaaaaaaaaaa0000aaaa
  | 4, 9 => 0xf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0fffffffffffffffff0f0f0f000000000ffffffffc0c0c0c0ffffffffc0c0c0c0ffff0000ffff0000ffff0000ff000000f0a0f0a0f0a0f0a0f000f000f000f000ccccccccccccccccccffccffccffccffff00ff00ff00ff00aa00aa00aa00aa00ccccccccccccccccc0c0c0c000000000
  | 4, 10 => 0xf0f0f0f0f0f0f0f0f000f000f000f000000ffff0000ffff0000ff000000ff00ccccccffccccccffccccccffccccccffff00cc00ff00cc00ff00cc00ff00cc00fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffff
  | 4, 11 => 0xffffccccccccccccffffcccccccccccc00000f0f00000f0f00000f0f00000f0fffffffffaa00aa00ffffffffaa00aa00aaaaaaffaaaaaaffaaaaaaffaaaaaaff0000ffff3333ffff0000ffff3333ffff111111111111111155555555555555550f0f0f000f0f0f000f0f0f000f0f0f00fffffffff0f0f0f0ffffffff00000000
  | 4, 12 => 0xf0f0f0f0f0fff0fff0f0f0f0f0fff0ffffffffffffffffff0000000000ff00ff333333333333333333330000333300000000000000000000ffffccccffffccccffffffff00000000ffffaaaa00000000aaaaa0a000000000aaaaa0a000000000555555555555000055555555555500000f0f0fff0f0f0fff0f0f0fff0f0f0fff
  | 4, 13 => 0xafafafaf00000000afafafaf00000000ff00ee00ff00ee00ff00ee00ff00ee00ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffff0000fffff0f0ffff0000fffff0f0ffffffff33333333ffffffff333333333333333300000000333333330000000033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00
  | 4, 14 => 0xcccccccccccccccccccccccccc00cc00ffffffff000000ffffffffff000000fff0f0f0f0f0f0f0f0f0f0f0f0f000f000eeeeeeee00000000aaaaaaaa00000000f0fff0fff0f0f0f0f0fff0fff0f0f0f0ffffffffffffffffff00ff0000000000f0f0000000000000f0f0000000000000ffff0000ffff3333ffff0000ffff3333
  | 4, 15 => 0xaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaffaaffffffffffaaffaafffffffffffafafafafafafafafafafafafafafafaffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000fcfcf0f0fcfcf0f0f0f0f0f0f0f0f0f011111111333333331111111133333333ffffffffffffffff000000ff000000ff
  | 5, 0 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c00000000ffffffff0f0f0f0fffffffff33223322332233223322332233223322f0fff0f0f0fff0f0f0fff0f0f0fff0f0ffffffccffffffcc00000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0accccc8c8ccccc8c8ccccc8c8ccccc8c800ff00ff00cc00cc00ff00ff00cc00cc
  | 5, 1 => 0xffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00ffff00ff00ee00ee00ff00ff00ee00ee00aaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaf0f0f0fff0f0f0fff0f0f0fff0f0f0ffeeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaa
  | 5, 2 => 0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffff0000ffff0000ffaa0000ffaa00000f0f0f0f0f000f000f0f0f0f0f000f00aa22aa22aa22aa22aa22aa22aa22aa22f0f0f0f0fffff0f0f0f0f0f0fffff0f0ccffccccccffccccccffccccccffcccc50505050f0f0f0f050505050f0f0f0f0
  | 5, 3 => 0xffff0000fcfc0000ffff0000fcfc0000000000000f0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff3333a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaffffffffcccc0000ffffffffcccc0000ffffff00ffffff00ff00ff00ff00ff00ff00fc00ff00fc00ff00fc00ff00fc00f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0
  | 5, 4 => 0xffffffffccccccccf000f000f000f000f0f0f0f0f0f0f0f00000ffff0000ffff0000fffffffffffffff0ff00fff0ff00fff0ff00fff0ff00ffff0000ffff0000eeee0000eeee00000f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffffffffffff0000000033333333ffff0000ffff0000ffff0000ffffffff
  | 5, 5 => 0xaaaaaaaa00000000aaaaaaaa33333333330033003333333333003300cccccccccccccccceeeeeeeeeeeeeeee0f0f0f0f0f0f0f0f0fff0fff0fff0fff00000f0f00000f0f0f0f0f0f0f0f0f0feeeeaaaa00000000eeeeaaaa00000000ffff00000f0f0000ffff00000f0f0000ff88ff88ff88ff88ff88ff88ff88ff88
  | 5, 6 => 0xcccccc88cccccc88cccccc88cccccc8800000000ffffffff00000000f0f0f0f0aaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00ffffeeee00000000ffffeeee000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00000000ffffffff00000000ff00ff00
  | 5, 7 => 0xff00ff00aa00aa00ff00ff00aa00aa00aafaaafaaafaaafaaafaaafaaafaaafaffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f00000f0fffff0f0fffff0f0fffff0f0fffffffffffff00000000fffff0f00000000000ff00ff33ff33ff00ff00ff33ff33ffaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
  | 5, 8 => 0xaaaaaaaafafafafaaaaaaaaafafafafaffccffcc00000000ffccffcc00000000000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff00000000000000000000ffff0000ffff0000f0f00000f0f0a0a0a0a080808080a0a0a0a080808080ccccccccccccccccc000c000c000c000
  | 5, 9 => 0xcccccc00cccccc00cc00cc00cc00cc00ffffffff00000000eeeeeeee0000000000000000ffffff0000000000ffffff00ff00ff00ffffffffff00ff00fffffffffff0f0f0fff0f0f0f0f0f0f0f0f0f0f0ffffffff00005555ffffffff000055555544554455445544554455445544554455555555555555555050505050505050
  | 5, 10 => 0xcccccccccccccccccfcfcfcfcfcfcfcfaaaaffffaaaaffffaaaaffffaaaaffff0000aaaa0000aaaa0000aaaa0000aaaacccccccccc88cc88cccccccccc88cc88ffccffccffccffccff00ff00ff00ff00ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff000000000000000000000000555555550000000055555555
  | 5, 11 => 0xffffffff00000000ffaaffaa0000000000000f0fffffffff00000f0fffffffffa0a0a0a0a0a0a0a0a0a0a0a0000000000000000000000000ff00ff00ff00ff00eaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaaffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff00000000000000000
  | 5, 12 => 0xffffffaa00000000ffffffaa00000000f0f0f0f0f000f000f000f000f000f000000f000f000f000f000f000f000f000ff0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0fffffffff0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccc0c0ccccc0c0ff00ff00ff00ff00ff00ff00ffffffffffffffff00000000fafafafa00000000
  | 5, 13 => 0xcccccccc00000000ccccccccffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000ffffffffff000000ffffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaa0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
  | 5, 14 => 0xffffffffffffffff00000f0f00000f0f00000f0f00000f0fffffffffffffffffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000cc88cc88cc88cc88cc00cc00cc00cc00aaaaaaaa00000000a0a0a0a000000000cceecceecceecceecceecceecceecceeccccccccffffffffccccccccffffffff
  | 5, 15 => 0xff000000ff0000000000000000000000ffffffff00000000ffffffff0f0f0f0fffff0000ffff0000ffcc0000ffcc0000ffffffffffccffcc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff00000f0fffffffff00000f0fff00ff00ff00ff00ff0fff0fff0fff0f55555555555555555555555500000000
  | 6, 0 => 0xffffffffffffff00000000000000000055555555444444445555555544444444ffccff00ffccff00ffccff00ffccff00ffff0000ffcc0000ffff0000ffcc0000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8fffffffffcfcfcfc0000000000000000fffff0f0fffff0f0ffff0000ffff0000aabbaabbaabbaabbaabbaabbaabbaabb
  | 6, 1 => 0xff00ff00ff00ff00ff00ff00ff00000000000000ffffaaaa00000000ffffaaaa00000000000000000f0f0f0f0f0f0f0fffffffffffffffffaa00aa00aa00aa00ff00ff00ff00ff00ff00ff00aa00aa0033333f3f33333f3f33333f3f33333f3f33333333333333333f3f3f3f3f3f3f3fccddccddccddccddccddccddccddccdd
  | 6, 2 => 0x55555050555550505555505055555050aa00aaaaaa00aaaaaa00aaaaaa00aaaafffffafafffffafa0000000000000000ff00ff00f000f000ff00ff00f000f000ffffc0c0ffffc0c0ffffc0c0ffffc0c054545454545454545454545454545454333333333333333333333333000000000000000000000000ffffff00ffffff00
  | 6, 3 => 0xff00ff00ff00cc00ff00ff00ff00cc00ccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0ffffffffffff0000ffffffff000000000f0f0f0fffffffff0f0f0f0fffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffff
  | 6, 4 => 0xabababababababababababababababab00005555ffffffff00005555ffffffff00ee00ee00ee00ee00ee00ee00ee00ee0f0f0f0f0fff0fff0f0f0f0f0fff0ffff0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c00000ffff0000ffff00ffffff00ffffffa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a200000000333333330000000033333333
  | 6, 5 => 0xcccccccccccccccccccccccccccc0000333333ff333333ff333333ff333333ff0000ffff0000ffff0f0fffff0f0fffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaffffffffffff0fff0fffffffffff0fff0ff00ff00ff00ff00fa00fa00fa00fa00fff0fff0fff0fff0ff00ff00ff00ff00
  | 6, 6 => 0xffff0000ffff0000cccc0000cccc33303330333033303330333033303330ffffffffffffcccc0000000000000000ffff0000ffff0000fafa0000fafa00000000000000000000ffffffffff00ff000000ffff0000ffff0000ffff00000000fff0f0f0fff0f0f0fff0f0f0fff0f0f000ff00ff00ff00ff00ff00ff00000000
  | 6, 7 => 0xffffff00ff00ff00ff00ff00ff00ff00cccfcccfcccfcccfcccfcccfcccfcccf00550055005500550055005500550055ffffff00ffff0000ffffff00ffff0000ffffa0a0ffffa0a0a0a0a0a0a0a0a0a0fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f000
  | 6, 8 => 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaa33333333ffffffff33333333ffffffffff03ff03ff03ff03ff03ff03ff03ff030000000033333333ffffffffffffffffffffffffffffffff0000333300003333f0a0f000f0a0f000f0a0f000f0a0f000ffffccccccccccccccccccccccccccccff00ff00ff33ff33ff00ff00ff33ff33
  | 6, 9 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0aaaaaaaa00000000aaaaaaaaaaaaaaaaffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000000000000000000fffff0f0fffff0f0ffffffffffffffff333333333333333333333333333333330000000000000000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0
  | 6, 10 => 0xffff000000000000fffff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a05f5f5f5f000000005f5f5f5f00000000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f55555550055555500555555005555550000000000fffff0f000000000fffff0f0aaaaaaaaaaffaaffaaaaaaaaaaffaaff
  | 6, 11 => 0xfafafafaaaaaaaaafafafafaaaaaaaaa00ff00ff00ff00ff00f000f000f000f0fffffcfcfffffcfc0000000000000000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000faf0faf0faf0faf0faf0faf0faf0faf0ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000
  | 6, 12 => 0xffffffffeeeeeeeeffffffffeeeeeeeeeeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffceeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffaaaaaaaa0000000000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaacccc000000000000cccc000000000000
  | 6, 13 => 0x55555555555555550000000000000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffaaffaaffaaffaa0000000000000000ffffffffffff00000000000000000000ccccccccc0c0c0c0ccccccccc0c0c0c0ffccffccffccffcc0000000000000000fafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffcc
  | 6, 14 => 0xffaa0000ffaa0000ffaa0000ffaa000044444444444444444444444444444444ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeefcfc0000fcfc0000fcfc0000fcfc0000ffffa0a0ffffa0a0ffffa0a0ffffa0a0
  | 6, 15 => 0xffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefefffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffffffccffccffffffffffccffccffeeffeeffeeffeeffeeffeeffeeffeefff0fff0f0f0f0f0fff0fff0f0f0f0f0
  | 7, 0 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfcf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffffffffffffccccffffffffffffccccffffffffa0a0a0a0ffffffffa0a0a0a0ffffffffffffaaaaffffffffffffaaaaffffffffffffffffa0a0a0a0a0a0a0a0fffffffffffffffffffffffff0f0f0f0
  | 7, 1 => 0xffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaafff0fff000000000fff0fff000000000ffffffffaaaaaaaaffffffff00000000f0f0f0f0f0f00000f0f0f0f0f0f00000fafafafa00000000fafafafa00000000fcfcccccfcfcccccfcfcccccfcfccccc
  | 7, 2 => 0xfcfcfcfc00000000fcfcfcfc00000000fffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccfafaf0f0fafaf0f0fafaf0f0fafaf0f0ffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfcfafa0000fafa0000fafa0000fafa0000
  | 7, 3 => 0xfcfcfcfcfcfcfcfcccccccccccccccccffffaaaaffffaaaaffff0000ffff0000fffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00cccccccccccc0000cccccccccccc0000ffccffccffccffccccccccccccccccccfafafafafafafafa0000000000000000
  | 7, 4 => 0x55550000555500005555000055550000ffff8888ffff8888ffff8888ffff8888ffffffffffffffff8888888888888888ffffccccffff0000ffffccccffff0000ffff0000000000000000000000000000fafafafafafafafaaaaaaaaaaaaaaaaafffffff0fffffff0fffffff0fffffff0ffaaffaaffaaffaaff00ff00ff00ff00
  | 7, 5 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeec0c0c0c000000000c0c0c0c000000000fafafafafafafafaf0f0f0f0f0f0f0f0f0f0f0f0000000000000000000000000fffffffffffffffffffff0f0fffff0f0
  | 7, 6 => 0xc0c0c0c0c0c0c0c00000000000000000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffff0000f0f00000ffff0000f0f00000ffffffffffff0000ffff0000ffff0000c0c00000c0c00000c0c00000c0c00000
  | 7, 7 => 0xeeeeeeeeeeeeeeeeccccccccccccccccffcc0000ffcc0000ffcc0000ffcc0000fffafffafffafffafffafffafffafffacccccccc88888888cccccccc88888888ff00ff00000000000000000000000000ffffffff00000000aaaaaaaa00000000cccccccc000000000000000000000000ffaaff00ffaaff00ffaaff00ffaaff00
  | 7, 8 => 0xffffffffffffffffffffffffccccccccffffffffaaaa0000ffffffffaaaa0000ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000fafaaaaafafaaaaafafaaaaafafaaaaaf0f00000f0f000000000000000000000
  | 7, 9 => 0xcccc0000cccc00000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc02004004
  | 5, 0, 0 => 0x707c1e03c1d500c0204804000136000030081c0101350000301c1b068065000030381905400500003038020600050001701c02020065000030581503c005000030401203c11500c100500f0001360000300812010115000030400503c0050000e0080d0300b50000a024020200650000301c020040650000300805010005
  | 5, 0, 1 => 0x300823054005000070081e0881d500c100480f0001360000905821080065000030401c03c135
  | 6, 0, 0 => 0x301c100900f0e580000c070e0370b80660003601c020900407580001c340402103c1d6000350d0020840f07580000c02020200cc0660000303832084310c180000c070902f0b8066000030b4100840f01980000c070b02b03c0660000301c0e0ac2a0198000240e008290800660002800c070402703d80000c070081e0100660002601c100900f01980000c250402403c066
  | 6, 0, 1 => 0x301c100844a01980000c070082412406600003008380dc3301980000c07090480b80660000301c470904601980000c070402411406600003008240bc3301980000c101100f0cc06600003038020500f10d80000c07040420fc066000070402103c3a10580001c240102e0e806600007100020843f0f980000c070083d03c0660000301c100f00f01980001c100903b0e8066
  | 6, 0, 2 => 0x316c100840f0f980001c5a1642103c5860000301c0e0ac0f15d80000c07040241580660000301c020905501980000c0e0085403c0b60000301c470903f01980000c53008240100060002800c070085201180000c070402414406600002090040cc3a01980000c070381908406600003140020480401980000c070384f138066000071344c03c3a01980001c0e0080f12c066
  | 6, 0, 3 => 0x301c100906a01980001c02010600e80660000301c691303b01980000c680082119c5f60000301c2103c6601980001c650402103c416000070d0640840f07580000c0e008630000b60000301c020906201980001c0e008610800b60000301c020bc6001980000c070402403c5f600003178100900f0198000a00301c100905d60000301c100845c10580000c07040270ec066
  | 6, 0, 4 => 0x9038780840f0c180000c07058210fc0660000301c020907701980001c760582103c066000071d4020840f01980000c071d02103c0660000301c100907301980000c071c82103c066000071000203c710f980000c07008241c0066000261a0100840f01980000c020500f1bc6e6000030900f1b43301980001c34008210fc1d600007038641b00f07580000c07008041ac066
  | 6, 0, 5 => 0x3038022000c02d80301c100480f01813700007008241fc3a01980000c07040211744160000e0080d0840c01980000c0703c601b40660000301c100200f0198001f8070d0020840f60000301c081f42001980301c100840f0001370007c01c100900f01980005c07038021ec0660000301c020900404580000c100901c03c0660000301c100907a01980000c07008381e4066
  | 6, 0, 6 => 0x301c1021c0f01980000c07008242180660000301c850900f01980000c0e0088403c006000031a0100840f17d80000c07008832080660002800c070402401180000c0e0401503c0060000301c241742e01980000c07008230540660000303802050201b980001c340086c03c1d60008101c100900f01980000c0e0080c0100b600007008080803a01980000c0704024080066
  | 6, 0, 7 => 0x301c8d090040198000a00301c100900f600003008241743301980000c07040242300660000301c100908b01980000c07040420800660000301c102280f01980001c40008210803e6000070d00203c7107580001c020e0370e80660000301c022240401980000c0e0080c03c0b6000030380203c881b980001c020902f0e806600007194020843f10580000c1003c600cc066
  | 6, 0, 8 => 0x3264980840f01980000c07008050100660000301c2425c5d01980000c0707c2403c0660000301c470902001980000c0e0080f2580660000301c950900f01980000c940402103c0660000324c100840f00180000c070580f1c40660000301c102480f01980001c09008242440660000301c100840f24180000c070382123c0660008e01c0209004019803040240480f018007
  | 6, 0, 9 => 0x3038020543f00180000c072842403c066000070900f1b43a01980000c0704021010416000a001c100902001980000c070409f0800660000301c02174600198000d8070402403c1d600003038020500f2798000a00301c101080f6000030b4100840f10580000c07008242740660000301c020849c01980000c1026c2103c3e60000301c100780f01980000c0700824268066
  | 6, 0, 10 => 0x301c100840f10580001c0e0840f2a00660000301c240102e0198000385a2602103c586000071940203c7110580001c34008210801d60000903802084200c18000a00301c470900f60000301c470908c01980000c070402429c06600003038020840f29980000c071344c010066000a501ca40900f01980000c07040240ec066000070380228c2015d80000ca20402103c066
  | 6, 0, 11 => 0x301c160842001980000c07090910b80660000301c4d1300f019800024af0402103c0660000301c02090ae01980000c530402403c0060240e008212b406001c000402403c330e8066000031a0ac0840f17d80001c0e0086c0801d60000301c10090ab01980000c500401203c06600003038020500f04580000c07040242a806600007008242a43a01980000c0e008140ec6e6
  | 6, 0, 12 => 0xb9038b828c0f01980000c07040242dc0660000301c02090b60198000b4650082703c0660000301c10090b501980023868008b403c0660000301c101083b01980000c0e0081c03c1360000301c02090b301980000c070402103cb26000b101c100840f07580000c2d040210fc0660000301c2703c6d01980000c07040242c006600007100020843b0f980000c02090040cc066
  | 6, 0, 13 => 0xbe00c0e0080c03d80001c650082108041600007008241743a01980000c07008041800660002800c070582103d80000c07008202f4066000030402703c3301980000c0711c240ec06600003038022f00f02d80000c070384c2ec06600007100022e80f0f980001c1003c600e806600007038021b08b07580000c070088301006600003008242443301980001c340082122c1d6
  | 6, 0, 14 => 0xc0e0081203c0004dc0001c34008210ec1d60000301c02090040c180000c07040c203c0660000301c020900415d80000c020540f1bc0060002d1948d0840f01980000c07008911800660000301c241746d01980000c070402103c3960000301c100900f04580000c07304240100660000301cc00082103d80000c07148040b806600007038bf0840f01980000c250402103c066
  | 6, 0, 15 => 0x301c102240f01980000c071344c3240660000301c243202e01980000c07040c703c0660000301c160843b0198000240e0082131806600003040241743301980000c02030240100660000301c590840f0c180000c0e0080c3140b6000030380203cc402d80000c07008241fc06600003038100300f02d80000c2d0400f1c40660000301c4d03cc301980000c02148040cc066
  | 6, 1, 0 => 0x301c10090d201980000c07008243440660000303802050d01b980001c0e0080d08406600003024160840f01980000c0733c240100660000301c020902201980033807038020840f600003038020542000180005c0e008213340660000301ccc0840f01980000c530582103c0060000301c1613c0f01980000c070404403c066000030380232c0f02d80000c07008ca090066
  | 6, 1, 1 => 0x301c020904801980000c070900f36806600007194020843b10580000c0733c2403c0660000703802084d90198000240e360210800660000301cc11480401980035c09008240100660000301c10090d601980000c07008243540660000301c101746001980001c02090040e80660002800c070080803d800238070402403c066000070385a3500f16180001cd30082403c066
  | 6, 1, 2 => 0x302807008080198001f0070402103c06600003038023780f00180001c1009c0f0e80660000301c100f02001980000c07020dd03c06600003038020303f02d80000c0704024370db60000301c100903101980000c07008230840660001701c020e02101980001c02090910e8066000030b4100842001980000c07090041b40660000301c380ac3701980000c070400503c066
  | 6, 1, 3 => 0x301c02090a9019803038100500f0000b7000072645a0840f01980038403038020500f60000301c10090e00198000a0030b4100840f6000030381403c2e1b980000c070b04c0ec0660000301c10090b301980000c10090040cc0660002d194020900f0198000a00301c020908c60000301c2403c6d0198000a00301c100903f60002800c07040df03d80001c10084860e8066
  | 6, 1, 4 => 0x70d01f0840f07580039407008240100660008e1a0100840f01980000c07008242080660000301c3839037019800038020840f38c06600c07008970100604dc0000c0e008150ec006000071002103c2e0f980000c071080f1b406600007008520103a01980000c0705821068066000030402403c3301980001c40008240100660000301c1009c5c01980000c07040e2090066
  | 6, 1, 5 => 0x71940209c0f10580000c101080f0cc0660000301c0e1303b15d80000c07040210fc4160000301c02224e9019800100020840f0cc3e60000301ce80900f01980000c0739c2403c0660000301cd80900401980000c070408303c0660000301c10084e601980000c07008380a80660000301c241305d01980001c100905d0e806600081264320840f01980000c0704004180066
  | 6, 1, 6 => 0x301c02020ef01980000c07040271740660000301c100900f15d80000c470900f0cc06600007008ee0840f07580001c0e1d84f03c0660000301c02090ed0198003b0090402103c066000030080c03c6f02d80001c020840f3ac3e60000301c211206d01980000c071344c0fc06600003038023a80f01980000c0e260210ec586000030b4100843b01980000c070400f180066
  | 6, 1, 7 => 0x301c4703c6001980000c073d024010066000340082103c3307580000c07040380dc066000071948d0840f10580000c100302403c0660000301c100902f01980000c07008f30900660000301c103c80f01980000c07008373c4066000070d02103c2e07580000c070083803c5760000301c10090f001980000c070402403c3060000301c100202001980001c400082403c3e6
  | 6, 1, 8 => 0x301c0e3dc4c01980000c02260240100660000301cf60900f3d580000c5b008240100660000301c100847001980000c071344c1580660002800c07040240818002040e0c82903c0660000301c1003c7110580000c2d00824010066000031a0e70840f019800238682b02103c06600007040240103a01980000c0e0080c0800b600c090082401006001c0001c2c008a303c576
  | 6, 1, 9 => 0xc070401403c0604dc0001c10090fe0e8066000071942103c2e10580000c070380f3f40660000301c02090fc01980000c2d0402703c06600003038020140f001800038020500f0e86e6000070d0020900f07580000c0e3ec2103c066000fa038020840f01980035c090402403c066000070402403c3a01980000c160840f0cc0660000301c0e008213e580000c073e097010066
  | 6, 1, 10 => 0x301c1009c0f019800194020840f0cc4160008e1a0020840f17d80000c07040241700660000301c2b0900401980001c101080f0e80660000301c020909101980000c0700824128066000074102403c3a01980000c070582403c0660000301d030900401980000c07408240100660000301d010905d01980000c070400f4000660000301c02090ff01980000c0704027010066
  | 6, 1, 11 => 0x70410b0900f01980000c0e0080c0ec0b60000301c691300f01980000c0e0090a0540060000301c4d1302001980000c070582103c306000070d0020842207580000c070200f0b80660000711c2403c3a01980000c07009090101360010801c780900401980000c070402441c0660000301c020910601980000c07040210804160000301c100848601980000c074144c03c066
  | 6, 1, 12 => 0x7440020840f07580301c02090040001370000301c1043c0f01980000c07040244380660000301c100910d0198000a00301c240102e6000030381503c2e00180000c020200f0cc066000070082103d0c07580000c0707c1e03c06600c070409703c0604dc000a00301c100903b6000032e4020900401980001c650082403c41600c100502403c06001c0001c400402403c066
  | 6, 1, 13 => 0x301c244582e01980000c07058211380660002800c02090040cd80000c070908c0b80660000301cb80900401980000c074544c03c0660000301ce4090040198000a00301c4d1300f60000301c100905d01980000c07450240100660011301c650082103d80000c074482403c0660000301c240fc6d01980000c07040920ec06600003444070080801980000c07008240106e6
  | 6, 1, 14 => 0x2800c0700804181800094650082403c0660000734c020840f0f980000c07040210ec4160000301c0e4600f01980000c07040421740660000301c02090c801980000c0e2602138058600003008242303301980000c073902403c06600003040240fc3301980000c0700808370066000070582103c3a01980000c070382b1e40660000301d170903b01980000c2d0840f1b4066
  | 6, 1, 15 => 0x70385a0840f0c180000c2d0402403c066000070241009020019803024100900f0180070000301c0e13c3b01980000c070088c18006600003478320900401980000c070403f1800660000301c0e4742103d80000c071344c0ec06600007194020900f0e580000c07040244700660000301c0e0080f46d80000c0e468210ec006000070082103d1910580000c070581b03c066
  | 6, 2, 0 => 0x3038020700f02d80001c0e1d82103c30600007194020845c10580002809038021ec0660000301c081f40f0198000a00301c020202060000301c104880f01980000c0e008140106e60000301c100912101980000c980402403c0660000316c100900f01980000c07040240100660000301c0e0081801980000c35008240100660000301c100912001980000c070082103d1f6
  | 6, 2, 1 => 0x2800c07008380dd80000c07040420100660002800c07008240bd80000c0e0081403c6e60004016c020840f0f980001c40008210103e600c0e0081403c0004dc0000c07038024940f60000301c160850e01980000c07008244900660000301c0e0092301980001c020200f0e80660000301c100900f01980000c070082401041600081038320840f0c180000c0704024244066
  | 6, 2, 2 => 0x301d040900f01980000c07090044a806600003038020480f04580000c070402703c4160000301ce70840f0f980001c400082103c3e6000070090b0840f0f980000c07090201b40660000301c104a52801980001c02168240100660002801c02090040e9800038020540f0e80060000301c083742001980001c0e0092703c0660000301c10090fe01980000c100840f498066
  | 6, 2, 3 => 0x301c020e12b01980001c020908c0e806600007101020840f0f980000c07038190540660000301c020782201980000c07190240100660012f01c024b80401980000c074b42403c06600007040240fc3a01980000c070410903c136000030082103d2c01980000c07040244ac066000032e40e1303b01980000c0711c240100660000301c101080f019800024af0082403c066
  | 6, 2, 4 => 0x2800c070900f1b580000cb90402403c066000030380c03c2e02d80000c990c82103c3060000301c4c03d3301980000c07008241180660000301c470900f01980000c10090200cc0660002d0402103c3a01980000c07040244c80660001701c0209004019800024991e02103c066000091a0100842001980000d11040244c40660000301c101480401980000c070080f4c0066
  | 6, 2, 5 => 0x301c101093201980000c070406309006600003038320843b0c180000c07040270fc06600c090582103c06001c0000c070402403c6e600c070402403c0004dc0000c07040211200660000301c02090040e580000c981642103c586000070d0020840407580000c070409f03c0660000301c0e0840f4d580000c072b02401006600003094020900401980001c40008214d03e6
  | 6, 2, 6 => 0x3038d80540f00180001c650082103c9060000301c100913701980000c0e008154380060002d194100840f01980000c070402419c066000b90b00228c0f01980000c070402432406600003038024d80f00180000c980582103c066000030380218c141b980000c0705821010066000070d0020840f07580000c07040201800660002800c100900f0cd80000c2d04021170066
  | 6, 2, 7 => 0x301c02090560198004bc07040a303c0660000301c020913b0198000b4650082103c4160002800c070400f18180000c0e0093a03c006000070380228d2b15d80001c0e0082103d3960000301c2103c6d10580000c07008240105f60000301c02090e901980000c5b008210103e60000301c160840f01980000c070903b1b40660000301d380900416180000c1026c2403c066
  | 6, 2, 8 => 0x17038025102101980001c0e0094303c5760000301c100854201980000c070080f2f4066000030382103d4101980000c070402450006600003040240ec3301980000c070840f4fc0660000301c1003d3e01980001c740840f0e80660002800c07008241758000240e1e02903c0660000301c100900f4f580000c070413c03c0660000710002085370f980001c6500821010416
  | 6, 2, 9 => 0x7024020202001980000d495202403c0660000301c10090c501980000c070402151c06600009264020842001980000c4d1300f0cc066000030d4100900f01980001c650082103c41600007194020849110580001c020840f5180660000316d020840f0f980000d450082103c066000030b4100845d01980000c100840f0cc4160000301c242dc6d01980000c240102e0cc066
  | 6, 2, 10 => 0x30380203d4c00180001c400402103c3e6000070410b0840f0f980020407008240100660001701c0e0ac2101980000c070402403c4160000301c041802e01980301c02048040181370000301c100ec6001980000d4b0402103c0660014a00c0e0081503d80001c0e2e0a303c57600007040240803a01980000c0e0401403c6e60007c01c020900401980000c020901c010066
  | 6, 2, 11 => 0x301c103cc2101980001c5a0402403c0660000353c0e0082103d8000a0070402403c3a600003008041803301980044c0301c100840f600003178100905d0198000d40e1902103c1d6000031a0020840417d80000c0e008150100060000e0080c03c3a02d80053807100020840f60000301c020200f01980000c075342403c06600c100841403c000f9c0001c02090860e8066
  | 6, 2, 12 => 0x8e1a0020900f01980000c07040240fc0660000301c100855201980000c07040df03c0660000301c080802e01980000c2d0402101006600007194020840f0e580300824048040180070012f01c104b80f01980000c071349703c0660002800c070082401180000c0e0081503c006000031a0100840f4f580000c070415103c0660000301c1009c2001980000c075404c03c066
  | 6, 2, 13 => 0xc5b008214dc3e6000070d0020780f0758000240e009550840660000301c020911601980000c0e0095403c00600003038020855301980000c0e008140fc6e60000301c020908c0198000a00301c020909160001701c100900f01980000c9300821010006
  | 7, 0, 0 => 0x356c020840f568067000a001c0e04021080067000035640e0082103c0670000301c0e0ac210dc0670000301c104242403c0670000000c2d0402103c0660000301d58008240100670000301c0e4e00f1c45870003601c0e0402103c1d7000360d40e0082103c1d70000301c0e008241740670000301c0e0903f0b80670000301c0e55c210ec0670000301c0e008215580670008e01c0e0082103c0670000301c024a421010067
  | 7, 0, 1 => 0x301c0e5800f0b80670000301d580840f0b83e70000301c0e0095f03c0670014e00c070402103c0670000301c0e0083b5780670000301c02084511bc0670008101c0e008210fc0670000301c0e0095d03c0670000301c020840f3c40670000301c0e2842103c0670001701c0e008210800670015c01c65008210ec067000070382103c6d0e806700007008590840f0e80670000301c021b00f1bc0670000301c02010711bc067
  | 7, 0, 2 => 0x301c0e040210ec06700c07194020840f0003e8000030d40e008210ec0670002800c070382103d2a70000301d64040210ec0670000301c0e0080f58c067000030b40e0840f0b80670000301c0e008215880670000301d380840f1bc5870000301c0e00821584067000070240e084200b806700003038020851c0cc0670002801c0e0085a0840f70000301c0e0093603c06700007194020900f0e80670000301c0e0080f1c45f7
  | 7, 0, 3 => 0x301c0e11c212300670000301c0e1ecdd03c067000070096803c6f0e80670000301c4d0840f0b80670003600c070402403c06700003038020903f0cc0670000301c100e02103c0670000301c0e0402129c0670000301c100502403c0670000301c0e3602103c3070000301c0e0096703c0670000703802084205980670000301c0e2d00f0b80670000301c0e0082103d6570000301c0e2b021080067000a501c0e2902103c067
  | 7, 0, 4 => 0x31400e0081403c0670000301c0e085210b80670000301c0e0090a0840670000301c0e1902122c06700003038980840f0b80670000301c0203c711bc06700003038020856b0cc0670000301c680400f1c4067000030385b0840f0b80670000301c0e084040b80670000301c020840f1bc5f70000301c0e5a82103c0670000301c020900f1b406700007038020845c0e80670002800c07038470840f70000301d690400f1c4067
  | 7, 0, 5 => 0x35c407008240100670000e0402103c330e80670000301c0e5c02103c0670000301c0e0080c03c0b700007038025bc370e80670000301c0e040212ac0670000301c0e040212a80670000301c0e008215b806700003560020840f0cc3e70000301c0e008215b40670000301c100900f0b80670000301c0e0086a1c40670000703802084a90e80670002800c07038640840f70000302807038021ec0670016c01c650082103c067
  | 7, 0, 6 => 0x301c0e008210ec417000d70240e0082141c0670000301c02090040180070000301c100857503c0670002800c07038020843f70000703802085070e80670000903802084200cc0670000301c02084aa010067000030380226021380067000030380f1c42e0cc0670000301c0e008215d00670000314c0e0402103c0070000301d73040210100670000703802085720e80670000301d140843f1bc0670000301c0e009290dc067
  | 7, 0, 7 => 0x301c0e0840f0b80670000301c020846a1bc0670000301c0e5e80f0b80670000301c0e084910b806700003134020840f0cc0670000301c34008210800670000301c0e008215e40670000301c0e040ba03c0670015c00c070402103c41700003038020840f5e006700003038022d00f0cc0670000301c0e008215dc0670002805c07038020840f70000301c0e0097603c0670000301c0e008212b40670000301c0e0093a03c067
  | 7, 0, 8 => 0x301c0e008215fc0670000301c650082703c067000030840f0b86f0cc06700003008100900f0cc0670000301c100840f5680670017e00c07039380840f70000303802085210cc0670000301c0e0082447006700003038020845403c0670000301c0e040212c00670017d238680082103c067000a501c0e1e02103c0670000303802084040cc0670000301c0e0097c03c0b70000301c020202103c0670000301d7b0082103c3e7
  | 7, 0, 9 => 0x301c0e084fe0b80670000301c0e0416803c0670000301d830082403c0670000301c0216421208067000034440e009440840670000301d820082103c0670000301c0e0083f1800670000301c2c008210100670000301c0e085810b80670000301c0e0840f6000670000301c100900f0dc0670000301c0e0086c0800670000301c0e040212dc0670000301c0e008212d80670002800c07038ac0840f70000301c0e040212d4067
  | 7, 0, 10 => 0xc09038020900f0180080000301c0e0080f6180670000703802084610800670000303802084910cc0670000703802084206140670000301c0e4e0210805870000703802168210ec0670000301d580082403c3e70000301c0e360211380670000301c0e085840ec0670002801c0e008210ec3a70000301c0e008e20840670003601c0e1902103c1d70000301c0e3d02403c0670000301c0e008213406e7000034780e0c82903c067
  | 7, 0, 11 => 0x3601c0e008210fc1d7000030b40e0082403c0670000301c0e6284c0ec067000070240e008240800670000301caf0082403c0670000301c0e0843b4a8067000b100c070402103c0670002800c0700821090047000030380218c2101800700003038020841503c0070000703802085890e806700007038100900f0e806700003039881300f0cc0670000301c0e61c2103c0670000301c99008210fc06700003038020840f0cc067
  | 7, 0, 12 => 0x2800c07038020844570000301c4d0082403c0670000301c2c0082103c0670000301c340082122c0670000301c100909703c0670000301d140840f63c06700007038d80840f0e80670000301c0e11c210ec0670000301c0e6384c03c0670000301c0e008201c4067000070082403c040e80670000301c100843f0183e70000301c0e0098d6300670000301c0e008210805f70000301c0e62c2103c06700007038020850e0e8067
  | 7, 0, 13 => 0x3038026500f64c0670000303802084fe0cc0670000301c10084240fc0670000301c0e0852b0b80670000301c0e0402903c0670000301c0e008244840670000301c0e0840f64806700003038022602403c06700003039020840f0cc0670000301c0e00821644067000030385b0082403c0670000301c0e008240100670000301c0e190210ec0670008101c0e0080f1c40670000301c0e0099003c0670002800c070d0020840f7
  | 7, 0, 14 => 0x301c0e0092203c067000030382b0840f0cc0670000301c02084242300670000301c68040210800670002800c07038021b00f70002800c07038020107170000301c0e0086c22c0670000301c02090041800670000301c020400f1800670000301d69040210800670000301c0e008216580670000301c0e0099503c0670000301c2403c2e1bc0670000301c0e3e09703c06700007038020845d0e806700007038210fc2e0e8067
  | 7, 0, 15 => 0x301c0e30421010067000034440e085310b80670000301c0e6682103c0670000301d500082103c0670008101c020840f1bc067000035f4680840f0b80670000301c020e0210fc0670001701c0e008210ec0670000301c2c008214180670015c00c07040210fc0670002800c07038020845170000301c991e02103c067000036640e0082103c0070000301d980082103c0670019701c0e0082103c0670000301c02084201bc067
  | 7, 1, 0 => 0x301c0e0845d1b406700003038210802e0cc0670000301c0e0082403c0670000301c0e085320b80670000301c0e0082103da170000301c0e00824244067001a000c070384c0ec0670008e01c0e0082119c06700003444070382b084067000035f4020840f67c0670015c01c650082703c0670000301c105bc2403c0670000301c0e6780f6740670019c0240e0082103c0670019b01c0e0082108006700003140070402403c067
  | 7, 1, 1 => 0x30082403c6f0cc067000036940e0082103c0670007e0d807038020840f7000032e40e0840f0b80670000301d1403c711bc0670000e008210fc330e80670000301c0e2b0210ec06700108038780840f0cc06700003038020852b0cc0670000301c02085a41bc0670000368c0e0082103c0070000301c0e008210105770002800c07008210106f70000301c0e0403f1c40670000301c100900f0181370000301c020840f688067
  | 7, 1, 2 => 0x301c0e008ba0fc0670000301c99008213a40670000301c0e008420100670003601c340082103c1d70000301c0e6a0210800670010800c07008240100670000301c0e0402703c0670002800c070380203c717001a701c0e008210ec0670000301c0e008210103070000301c0e0088c1c406700c07040210500f0183e80000301da60900f0b80670000314c0e008210fc0070000301c0e0088b1c40670000301c0e0080f530067
  | 7, 1, 3 => 0x2800c075a4100840f7001ac01c0e0082103c0670000301c0e0087b3bc0670000000c07040240800660000301c0e009ab03c0670000301c0e0840f6a80670000301c0e009a903c0b70000301c100843f1bc0670000301c0e008243f806700003038020840f4980670000301c0e40c2403c0670000301c0e3042103c0670000301c090402403c0670000301c0e4082403c0670000301c0e008150100670000301c2c008214ac067
  | 7, 1, 4 => 0xe100c07038020840f70000301c0e0ac213700670000301c0e0082103c5770002800c070082103c6f70000301c020848c1bc0670000303802200210300670003601c0e0086c03c1d70002800c071a0100840f70000301c02090040cc0670000301c020848b1bc0670000301c0e0ac2403c0670000303802085320cc0670000301c0e0407b0800670000301dad0402103c0670000301c0e0840f0b86e70000301cf80402103c067
  | 7, 1, 5 => 0x301c0e18c210b806700003698020900f0cc0670000301c34008210ec0670000301c0e0082703c417000035c40e0081401006700003038100845d0cc0670000301c0e0082103c30700003038020840c0100670000301c0e008216b80670000301c0e1303b1c40670002800c07038020846a70000301c02084e61bc06700c07038100840f0000b80000301c0e009294a00670000301c0e6209703c067001a000c070402403c067
  | 7, 1, 6 => 0x301c0e008244ac0670000301c0e085b20b80670000301c0e084c80b80670000301c0e6c42103c0670002800c0e0840f0b83370000301c0e0081503c067001a000c070083803c0670000301c02090040e80670000301c0e090200b80670000301c0e0084203c06700003038d80c82103c06700003039b00840f6bc06700007038020851c0e80670000301c0e009680fc067001a001c0e28c0f0b80670000301c990088903c067
  | 7, 1, 7 => 0x301c211303b1bc0670000301c0e008ca08406700003038020840f0cc6e70008101c0e008210800670000301c0203c601bc0670000301c0e0843b6d40670000301c0228c2401006700007194020900f0181d7000076d00e008210800670000301c0e0086c0ec0670000301c0e009b303c0b700007038020903f0e80670000301c0e0090903c1370010801c0e1e02403c067000032e42c0082103c0670000301c990080f1c4067
  | 7, 1, 8 => 0x301c020904c01006700003038020840f6ec06700007560020840f0e83e700003039140840f0cc067000a001c0e008201c40670000301c0e6e82103c0670000301c0e084670b80670000301c100900f4a00670015c01c652342103c0670000301db90402103c0670000000c0e0080c03c0b600003039b80082103c067001b700c07039b60840f70000301c0e084c90b80670000301c1003c710183e70003601c0e0080f1c41d7
  | 7, 1, 9 => 0x301c0e008290fc0670000301c0e009be03c067000030380218c210cc0670000301c0e085370b80670000301c0e009bd0100b70000301c0e33c210100670000301c93008210100670000301c0e4e0210ec587000090386800821080067000035c40e0081403c067000034440e008244c406700003038020840c03c0670000301c0e009bc03c0b70000301c0e00852010067000035f4680082403c06700003444070402403c067
  | 7, 1, 10 => 0x7038022d00f0e80670000301c0e040213480670003601c020840f1bc1d70000301c0e0095403c0670001701c0e008214c40670000301c0e7042103c0670000303802090200cc0670002d038020840f0e80670000301c0e008244c806700003038b80840f0cc0670002800c0703802085c07000000a00301c100900f6000070380f1c42e0e80670000301c100900f1c40670000301c0e0840f6fc067001a00380228c0f0cc067
  | 7, 1, 11 => 0x1a001c2c008a303c0670015c00c070400f1c40670000301c0e3500f0b80670000301c0e04024174067000037100e0082103c067000032e40e0082403c0670008e01c0e0402103c06700007134020840f0e8067000a001c02084201bc0670000301c0e008214ac5770000301c0e0083b1c406700003039c30082103c00700007038d30082103c0670000301c0e008210ec5f70000301c0e360214380670000301c0e0080f708067
  | 7, 1, 12 => 0x303802084c90cc0670000301d7b0402103c0670000703802085210e80670000e008980840f0e80670000301c2c2e02103c0670000301da60080f180067000d70240e008210100670000301c0e0402135806700c070402125c0f0183e80000301c0e008213540670000301c0e0ac0f0180b7001c700c0703802085c670000e16c020840f0e80670000703802084040e80670000301c020e00f1c40670000301c0e40821714067
  | 7, 1, 13 => 0x301c0e009cd03c0670000301c0e0089f03c0670000301c0e0085203c0670000301d14084201bc0670012f00c070402103c0670000301c0e4e02103c307000070840f0b86f0e806700007008100900f0e80670002800c070382403c2e7001cc00c07038020840f70000372c0700824010067000034780e0c8210c40670000301dca0082103c0670000301c100840f7240670000301dc80840f1bc0670000303802084670cc067
  | 7, 1, 14 => 0x301c10090dc03c0670000301c0e7442103c0670000301c68040210ec0670000303802085370cc0670000301c0e008211200670000301c0e0840f3680670000301c0e008ab1c40670000301c0e008d43800670000301c0e008377400670000301c0e008aa1c40670000301c0e0082173c0670000301c0e009bd03c0b70000301c0e33c2103c0670000301d69040210ec0670002800c07038020842070000301dce00821010067
  | 7, 1, 15 => 0x301c0e4502403c0670000301c0e084041b40670000301c0e008270fc0670000301c0e0080f75006700007009d30840f0e80670000301c02164210100670000301dd20402103c0670000314c0e0080f1c40070000301d73008041c40670000301c0e2342103c4170002820407038020840f70000301c0e1e02903c0670000e0080f1c4330e80670000301c0e0082403c6e700c07038020900f0001380000301c020843b1bc067
  | 7, 2, 0 => 0x3038210ec2e0cc0670000301c0e008630900670000301c100900f1b40670000301d580402403c0670000301c6500824010067000d70240e0082103c067000032e40e0082103c57700003038023500f0cc06700007039881300f0e80670000301c0e009d703c0670000301c020840f7583e700007038020840f0e80670000703802084910e80670000301c025a02403c0670000301c0e009d503c06700003008981642103c067
  | 7, 2, 1 => 0x314c020840f1bc007000020840f1bc330e80670000301c0e008201800670000301c0e009da03c0670002800c0e0082403c3370000301c0e04021370db7000030b40e008211700670000301c0e0840f7640670000301c020900f7600670000301c0e008b01c40670000301c02084ab1bc0670000301c0e040210c40670000301c0e2e02403c0670000301c0e008424c80670000301c1003c711bc0670000301c02084aa1bc067
  | 7, 2, 2 => 0x2800c07038100843f70000301c021642103c0670000703802084fe0e80670000301c100840f7840670000301c0e008243240670000301c022e80f1bc06700003038020853178006700007039020840f0e80670000301c0e03d5e0b80670000301c0e77c0f7780670000301c025a0041bc0670015c01c650840f0b806700003024680402103c0670000301c0e7742103c0670000301c0e008217700670000301c0276c24010067
  | 7, 2, 3 => 0x70382b0840f0e80670000301c650082403c0670000301c0e008217900670002800c07038020848b70000301c0e0082178c0670000314c07008240100670000301c65008242440670002800c074502103c6f70000301c02084b01bc06700c07024100840f0183e80000301c021a4210ec0670000301c0e7882103c0670000301c99008210800670000301c0e0840f1b40670000301c0e374210800670000301c0e0082419c067
  | 7, 2, 4 => 0x301c0e040212cc0670000000c07090040b80660000301c0e2e02103c5770000301c020402703c067001a001c0e008a303c5770000301c0e084c50b80670000303810084040cc0670000301c0e008244dc0670000301c10084200183e7000030d40e0840f0b80670000301c0e008217940670003601c0e008210801d70002d038650082103c0670002800c07038020848c70008101c990082103c0670000000c07040240ec066
  | 7, 2, 5 => 0x301c020900f7a00670000301c0e0903b0b8067000030380203d5e0cc06700017038020840f0180070000301c0e040213800670000301de70840f1bc06700007038210802e0e8067000035c4070402403c0670000301c025a00f1bc0670015c194020840f0cc0670000301c10084240800670000301cf60402403c0670000301c0e00821371e670000301c0276c2403c0670000000c070402103c41600007560400082103c3e7
  | 7, 2, 6 => 0x301c020e0210800670015c00c07040210800670000301dee0082103c0670002800c07038211303b7000035c40e0081403c6e70002800c070380203c6070000301c0e008212a4067000070082403c6f0e80670000301ded0082403c0670000301c0e009ec03c0670000301c0e009eb03c067001ea00c070402103c0670002800de9038020840f70000301c100900f0180070000301d380082401006700007038020852b0e8067
  | 7, 2, 7 => 0x303802084c50cc0670000301c0e008215c80670000301c020912e0100670000301c0e085624a80670000301c020840f7c806700003038100840f0cc0670000301c0e008217c40670000e1005b0082103c0670000703840008210100670000301c0e009f00840670008101c0e008210ec0670000301c0e234210fc0670000301c0e0840f0b84170000301c0e008630180b70000301c0e1300f7bc0670000000c071344c03c066
  | 7, 2, 8 => 0x2800c07264020840f70000301c6800824010067000035c40e008630500670000301c0e009f603c067001f501c0e0082103c0670000301c021ec0803c0670000301c0e1ec0f0b806700c09038020850e0180080000000c02090040cc0660000301d6900824010067001f401c0e0082103c0670011103802085310e80670017d1a0020840f0e80670000301c0e7cc4c03c0670008e01c0e008210fc0670012f01c0e008a303c067
  | 7, 2, 9 => 0x34780e0c82403c0670002800c070402103c3e700003038020903b0cc067000e501c0e0082101006700003038020840c03c0b70000314c0e008210800070000301c0e0080f4f80670003601c0e0082122c1d70000301c4d0402403c0670000e00821080330e80670000301c2c0402103c0670000703802085320e80670000301c020a40f1bc0670000301c0e0093c03c06700c09038d80840f0180080000301c0e040201c4067
  | 7, 2, 10 => 0x7038400082103c067000070380242c2103c0670000301c0e008ba0800670008e01c0e2b02103c06700007698020900f0e80670000301c0e0844c1740670000301c0e008217e406700007038100845d0e80670000301c0e0082150806700003038020500f0000b7000b9038020840f0e80670000301c0e7e02103c067000037dc0e0082103c0670002828007038020842070000301c0e008245000670000301c0e04024010067
  | 7, 2, 11 => 0x301d140843b1bc067000070240e008211140670000301c0e008217f00670000301c100840f019fb7000070385a0840f0b80670000a0240e0082103c0670002801c0e0840f0b83a700003038d82602103c0670000301c10084201bc0670002800c07040210900f7001fa03802084200cc0670015c01c650082403c0670000301c0e39c2103c0670000301c0e5bc2b0dc0670000301c0e3602101006700003038020840f0cc417
  | 7, 2, 12 => 0x202038020840f59806700007038780840f01a017000e501c0e0082103c067000030d40e0082403c0670000301c0e8002103c0670002800c07008380840f70000301c0e009ff084067000285700301c100840f70001701c0e0096f08406700007038020840f0e86e70000301c020fc711bc0670002800c07038020843b70000301c0e3a02103c0670000301c020840f7f80670000301c0e009fd03c06700003038021ec0f0cc067
  | 7, 2, 13 => 0x303802084bc03c0670000301c0209c0f1bc0670000301c0e009680800670000344407038021ec0670000301c0e008243140670000301c0e0082143406700007039140840f0e80670000301c0e0082151c0670011e0240e1e02103c06700007038021682138006700007038404082103c0670000301c02090040181d70000301c3407c2103c0670000301c02040241740670000301c0e008216240670000301c0e0402403c067
  | 7, 2, 14 => 0x703802090200e806700003038020860503c0070000301c0e0082181006700007038b80840f0e80670002800c0703802084ab70002800c070381003c7170002800c0703802084aa7000034780e0c82103c3070000301c0e3602103c0670000301c100900f1800670000301c0e00a0303c067000070380218c210e80670000000c07008041800660000301d14084aa1bc0670000301c0e008214380670000301c0e090970ec067
  | 7, 2, 15 => 0x30382103d2a0cc067001fa038020840f8300670000301c0e82c2103c0670000301c0e0843f0b80670000301c0e00a0a03c0670000301c021ec201bc0670000301c2c4b42103c0670000301c0e2b0218240670000301c0e0083b1800670000301c0e00821820db70002800c075cc020840470000301c0e0082103e0770000e0085a0840f0cc067000038180e0082103c06700028038020840f0cc3a70000352c0e0082103c067
  | 7, 3, 0 => 0x301c99008210ec0670000301c0e008290800670000301c0e83c0f1c40670002800c0703802084b070000301c0e0402103c5770002800c070402103c6f70000301c028380f1bc06700003038470840f0cc0670000703840008214d00670000703802084670e80670000703802084c90e8067000078340e008210800670000301c0e0082403c4170002800c07038022e80f70001701c0e0840f0b80670000301c0e00955084067
  | 7, 3, 1 => 0x3601c0e008210ec1d700c0e008210500f0003e80008101c0e0082903c0670000703802085370e80670000301c0e0402103c3070000301c0e0087b37006700007038400082103c3e700003038020500f85c06700003038640840f0cc0670000301e160082403c0670000301c0e00a150840670000301c0e008218500670021301c0e0082103c0670000301e120082403c0670000303a110082103c0670000301c0e8402103c067
  | 7, 3, 2 => 0x31a0100840f01800700003038020843f0cc0670002800c07038025a00f70000301c0e0088403c0670000301c0e008d21c40670000301c0e2340f1c40670000301d145a00f1bc0670000301c0e0401503c0670000301c0e470710b80670000301c020c8240100670000301c0e0404203c067000038640e0082103c0670000301e180082103c0670000301c100843b0183e70010800c070402403c0670000301c0e040213c0067
  | 7, 3, 3 => 0x7038021682403c06700003024990082103c0670002801c0e0082403c3a700007038020861b0e80670000301c100900f0cc067000be00c07038026f40f7000070240e008211a806700007038210ec2e0e806700017038020840f0cc0670000301c10084240ec0670008e01c0e0080f1c40670000301c023b82103c0670011300c07038020840f700007038023500f0e80670008e01c0e0082103c5f70000301c0e00a1a03c067
  | 7, 3, 4 => 0x301c02084d21bc0670000301c0e008270800670000301c0e0900f4a80670000301c8d0840f1bc0670000301e1d0402103c06700003038020840f3100670000301c020e0210ec0670015c00c07040210ec067000035c40e0401403c0670000301c214702e1bc06700003038100840c03c0670000301c0e040210bc0670000301c0e008f30840670000301c2c008210fc0670000301c0e00a1c03c0670000301c21090040b8067
  | 7, 3, 5 => 0x2800c07038020a40f70015c01c020840f4640670000301c0e0080f8840670000301c020840f8800670000301c0e11c2403c0670000301c340840f0b806700c07040210900f0180080000301e1f0082103c0670000301c02164d403c0670000301c0e084450b80670008e01c020840f1bc0670000301c100900f0e80670000301c0e0095103c0670000000c070080808006600003038ac0840f0cc06700003038028782103c007
  | 7, 3, 6 => 0x703810084040e80670011e038320840f0e80670008e01c0e008218900670000e008210ec330e806700c0903802084040180080000301c0e00a2303c0670000301c0e008218880670000301c2c0096f03c0670000301c4d0844c03c0670000301c0e0096f0a80670000301c0e1902403c0670000301c1028c2403c0670000301c0e0403b1c4067000035605b0082103c3e70000301d58008210103e70012f01c0e0092e03c067
  | 7, 3, 7 => 0x301c100904c03c0670000301c0e008df03c0670000301e290402103c0670000300821090040cc0670000301c0e008311c4067000030b40e008210100670000301c0e008218a00670000389c0e0082103c0670000301c0e1b00f0b80670000301c0e010710b80670000301c0e0844c484067002260a00301c100840f70000314c0e008210ec007000035f407008240100670000301c0e086250b80670000301c0e00821470067
  | 7, 3, 8 => 0x1701c0e0082403c0670000000c07008240bc066000070380203d5e0e80670000301c4d008210100670000301c0e041bd03c0b70000301c160840f0180070002800c07038100842070000301c930402103c0670000301c0e008ba0ec0670000301c0e008240fc067000035b0070402103c0670000301c0e008215480670000301c0e008b40100670000301c0e0405203c0670000301c0e084510b80670000301c0e008dc1c4db7
  | 7, 3, 9 => 0x301c210102e1bc0670000301c02040240100670000301d580082103c3e70002800c07038020fc7170000000c07008380dc0660000301c0e3d02103c067000030d0020840f0cc0670000303802084450cc0670000303802260210100670000301c0e3e04c03c0670000303802084cb03c0670000301c0e3d82103cf570001701c0e00821370067000030385b008210100670000301c100843b1bc0670000301c0e009bd3140b7
  | 7, 3, 10 => 0x301c0e0080f8b80b70000301c0e0840f0b85f7000030940e0082403c067000d70240e0402103c0670000301e2d0402103c0670000301c02084dc1bcdb70000301c0e00a2c1c406700007038100840f0e806700035038020840f0e806700c09038020840f0180080000301c0e234218ac0670000301c02084311bc0670000301c026f4240100670000301dce0080f57806700003038028a82103c0670000301c0e0096003c067
  | 7, 3, 11 => 0x23001c0e0082103c1d70000301c028bc2103c0670000301c100900f1740670000301c0e4e0213805870000001c02090040e80660000301c990082903c06700003038021b00f0cc067000030b40e0082103c0670000303802010710cc0670000301c10084aa1bc067000070240e008210800670000301c0e03c710b80670000301c0e2b02403c0670002800c070380209c0f70000301c0e304210fc0670000703802084c50e8067
  | 7, 3, 12 => 0x301c680840f1b40670000301c0e008210fc5770000301c0e0082403c3970002800c07008210fc6f70000703840008214dc0670000301d881344c03c0670000301c4d0082103c0670000301c02085741bc0670000301c02090040183e70000301d690840f1b40670000303802084510cc0670000301dce0402103c0670000301c0e008b403c06700007038340082103c1d70000301c0e008800840670000301c0e009680ec067
  | 7, 3, 13 => 0x301c2103c2e1bc0670000301c020402403c0670000301c590402103c0670000301c0e234210800670000703810084fe0e80670000301c0e008210fc30700003039380840f0cc5870000301c0e450218c40670002800c07038021ec2070000301c0e008e01c406700003038022602103c0670000301c0e0083c03c0670000301c0e6204c01006700007038020903b0e8067000030385b0082103c0670000301d584082103c3e7
  | 7, 3, 14 => 0x301c0e0096f03c57700003038020840f0cc5f70000301cd80582103c0670000301c0e008218cc0670000301c0e008150fc0670015c01c65008211700670000301c650402403c0670000301c0e0846a0b80670000301c100840f67c0670000301c0e008420fc06700007038020840f0e84170008e01c0e008210800670000301c020840418006700003008210106f0cc0670000301c0e0082103e3270000301c0e009682a8067
  | 7, 3, 15 => 0x301c0274c2103c0670000301c023d82103c3e70015c00c07008240100670000301c340082403c0670000301c0e008241140670000301c0e008290ec06700007038021ec0f0e8067000030385b4082103c0670000301c0e408210100670000301c0e404211740670023601c0e1e02103c06700003038021100f0cc0670000301c0e008213723570000301c0e0082103e347000030380203c710cc067000035240e0c82103c067
  | 7, 4, 0 => 0x301c0e8e82103c0670000301c2c0080f1c40670000301c100840f0181370000301c0e040211700670000301c0e0ac210100670000301c0e6204c03c0670000301c105a00f1bc067000038e40e0080f8e0067000078dc0e0082103c0670000301c0e0097a03c0670000301c0e0082112806700007039040840f0e80670000301c02090120100670000301c0e0582103c0670011e0240e008210800670000301c02084e01bc067
  | 7, 4, 1 => 0x3038020846a0cc0670000301c0e1ecdd0800670000000c070900f1b4066000038f40e0082103c0070000314c070402403c0670000301c0e00824144067000030082103c6f0cc0670000301ded0402403c0670000301c0e1e02103c307000031a0100840f0cc0670000301c0e0863c0b80670000301c0e041eb03c067000035c40e008140fc067000035a4100840f0cc06700003038020840c0fc0670000301c0e0863b0b8067
  | 7, 4, 2 => 0x10801c0e1e021010067000070402103c3a9080670000301c0e4e02403c5870000301c0e008213f8067000039040e0082103c0670000301c0e0402141c0670002800c07038214702e70000301c0e40c2103c0670000303802086400cc067000030240e0082903c0670000301c0e8fc2103c0670000301c0e4082103c0670000301c02080711bc0670000301c0e00a3e03c0670000301c0e008212ec0670000301c0e0416f0dc067
  | 7, 4, 3 => 0x35f468008b403c0670000301c0e0ac2103c067000a000c07008240100670000301c0e008211704170000301c0e008270ec0670002823807038020840f7000030385b0082103c3e70000301c0e9142103c0670000301c02090041bc0670008101c0e008210c40670000301e440082103c0670002800c0703802084d27000070382103d2a0e80670000301c0e0840f90c0670002800c070388d0840f70000301c020404203c067
  | 7, 4, 4 => 0x7038640840f0e8067000035f468008210100670000301c0e92c2103c0670000301c0e00a4a03c0670000301c0e009bd0fc0b70000301c02090040180b70000301c020900f9240670000301c02085961bc0670000301c0e00a4803c0670000301d380402403c067000036b4020840f91c0670015c00c070402703c0670000301c0e0082403c5f70000301c0e008520fc06700007038029180f0e806700007038470840f0e8067
  | 7, 4, 5 => 0x301d690402403c0670000703802086520e80670000301e510082103c06700007038020840f9401d70000301c100912e03c0670000301c020202108006700c0e040210500f0180080000301c0e084200b806700007038400402103c067000070381042c2103c06700003524680082103c0670000301c0e93c2103c0670000301c0e9382103c5870024d01c0e1e02103c067000070085a1642103c067000039300e0082103c067
  | 7, 4, 6 => 0x301da6008240100670002800c07038100843b7000032e40e008210100670000301c0e3040f1c40670000301c0211c2403c0670000301c0e00a5503c0670000301c020900f1bc0670000301c680402403c067000d70240e008210fc0670000301e540082101006700007038020843f0e806700007038650082103c4170008101c0e0840f0b80670000301c0e94c2103c0670010801c0e1e02103c0670000000c100900f0cc066
  | 7, 4, 7 => 0x301c0e040214380670000301c022902403c06700003038020840f96c0670002800c07038020843170000301c0e0080f1c4577000035f4680082103c0670002800c070080f1c46f70000301c0e008219680670000301c0e0840f9640670025801c0e1e02103c0670002800c07038210102e70000301c0e0840f95c0670000301c34008210880670000301c0e008241a80670000301c100900f018db700003038020840f958067
  | 7, 4, 8 => 0x3038320840f97806700003038026f01403c0670000301c0e008241cc0670000301c0e0843f1b40670000303802084200cc0670000301cc10840f1bc0670000301c0e008210106e70000301c02164210fc0670025d00c07008240100670000301c02084240bc0670000301c0e0080f1c430700007038ac0840f0e80670000301c0e00a0503c0b70000301c100900f010067000030382403c2e0cc0670000301c0e00821970067
  | 7, 4, 9 => 0x301c0e008219840670000301c2c008210800670000301c020840f1bc5770000301c020840f4300670000301da60082403c0670000301c0e040211740670000301c0e0840f980067000032e40e0082103c0670000397c0e0081403c0670000301c0e4502101006700081038020840f0cc0670000301c65008240fc0670000301c020e0210dc0670000301c026ac0f1bc0670000301c0e4482103c0670000301c021e024010067
  | 7, 4, 10 => 0x399007038020840f70000301c0e234210ec0670002800c0e008210103370000700821090040e80670000301c020840f1bc3070026301c0e0082103c0670002800c070382103c2e70000301c0e0848c0b80670000301c100900f0181d70000301c0e2e0210100670000301c0e0844c3240670000301c0e0848b0b80670000301c0e0843b6740670008101c0e008219880670000301c0e00990080067001a001c0e008a3010067
  | 7, 4, 11 => 0xc07038020840f0001380000301c020540f1bc0670000301c0e008b419c06700003038020300f1c40670007c01c0e0082403c0670000301c0e0082f1c40670000301c021080f1bc0670008e01c0e008210ec0670000301c0e0080f9940670000000c070400f1800660000301c0e45c210ec06700003038020901c03c0670000301c025a03f1bc0670000301d58008214dc3e70000301c0e085160b80670000301d690404203c067
  | 7, 4, 12 => 0x301c0e99c2103c06700003478070082401006700007194020840f0743e70000301c0e4502103c0670000301c0e0080803c0670002800c0703802084e07000070d0020840f0e80670000301d010402403c0670000301c99008210c40670000703802084450e80670000301c0e6200f30c0670000301c4d008213240670000301c0e0082103c6e70000301c0e0082103e6670000301d100082103c0670000301c0e0086103c0b7
  | 7, 4, 13 => 0x703802010710e80670000301c0e2e02103c067000034502103c6f0cc0670026c038020840f0e80670000000c0700824174066000030385b008214dc0670000301c0e03c600b8067001a001c0e008a303c0670000301c0e008630840670000301c0e77c210ec0670000301c0e3902103c0670026b01c0e0080f9a80670000301c0e0080f9a406700c07038020480f01813800003038100843f0cc0670000301e680082103c067
  | 7, 4, 14 => 0x34780e9c42103c067000039c00e0082103c0670008101c0e0082403c0670000703802084510e80670000301c0e008216c80670000301c0e0866f0b80670000301e6e0082103c0670002800c0e0082103c3370000301e6d0082403c06700003038020848c0cc067000035c4020500f1bc06700003008210300f1bc0670000301c020842f1bc0670000301c0e0082408006700003038020848b0cc06700007038021b00f0e8067
  | 7, 4, 15 => 0x301c320402403c0670000301c020ec711bc0670000301c0e6204c32406700007039380840f0e85870002800c070b0020840f70000301c0e008219d00670000303802260d403c0670000301c0e9cc2103c067000032e40e008214ac0670000301c020582103c0670000703a720082103c1d70000301c2103c6d0183e70000301c990840f0b80670000301c0e008d40100670002800c07038020807170000301dce008041c4067
  | 7, 5, 0 => 0x7038020840f0e85f70000301c0e0080f9e40670000301c0e3d82103c5870000301c210900f1b4067000a001c0e084200b80670000301c0e0082103e7870000301c0e3042108006700003038680082103c5f70000301c0e00a7703c0670000703840008210fc06700007008210106f0e80670002800c07038020900470003601c0e0840f0b81d70027601c0e0082103c06700003478071642103c0670000301c0e9d42103c067
  | 7, 5, 1 => 0x15c00c070840f1b40670000301d381642103c58700003524070402403c0670000301c022a8711bc0670000301c026f40f1bc0b70000301c0e008210805770002800c07008210806f70000301c0e9e82103c067000030380226c2103c0670000301c0e04021470067000d70240e0080f1c40670000301c021480f1bc06700003038211303b0cc067000070380203c710e8067000030380203c600cc0670000301c0e0088703c067
  | 7, 5, 2 => 0x7038d81d82103c067000034780e0c821010067000075a4100840f0e80670000301d140900f1bc0670000301c020840fa000670000301c020867f1bc0670000301c0e0843b0b806700003264020840f0cc0670000301c0e008219f8067000034440e008213340670000301c0e008d403c0670000301c0e9f43b1c40670000301c0e0088a03c0670000301c0e008210803070000301c0e040240fc0670027c00e7b038020840f7
  | 7, 5, 3 => 0x301c0e00815080067001a001c0e008a34ac0670002800c07038020900f7000071a0100840f0e80670000301c0ea102103c0670000301c0e008242300670000301c380840f0b80670000301c0e0082103e8370000301c0e0082422c0670008101c0e0082103c3070000301c0e008420800670000301c0e0851ca080670000301c0e408214dc0670000301c0e00a8103c0670000301c025a00f7240670015c0b4650082103c067
  | 7, 5, 4 => 0x7038020840fa1806700c09038100840f01800800007038020846a0e8067000a003802084200cc0670000301d580402103c3e70000301c0e03c711b4067000030402103c330183e70000301c021640f1c406700007038023f8710e806700003038020500f0186e70000301c0e0080fa140670000301c0e2e0214ac0670000301c0e360210fc067000d7024020840f1bc06700036038020840f0cc1d7000070082103c6f0e8067
  | 7, 5, 5 => 0x301c0e00821a2006700003040210900f0cc067000030b40e0402103c0670000301c02085dc1bc0670000301c0e084ab0b8067000070240e040210800670014e00c07560020840f70000301e7d0843b1bc0670000301c0e084aa0b806700c0e008240480f0180080000301c0e0840fa1c0670000301caf0402103c0670000301c0e00804578067000035f4070402403c06700c0703802084ad0180080015c01c6500821010067
  | 7, 5, 6 => 0x301c0e00821a300670002800c07038c10840f7000035c40e008140800670000301c0ea2c2103c0670000301e7d0082401006700003038020840c0800670000314c0e0840f0b80070000301d73084040b80670000301c0e0089203c0670000301c0e0082103d3d70000301c0e00821a280670000301c0e040b403c0670000301c0e0082103c9070000301c2103c6d4a80670000301c0ea242103c0670000e0840f0b8330e8067
  | 7, 5, 7 => 0x3038980402103c0670000301c0e0085c1c40670000301c0e0904c0ec067000030385b0402103c0670000301c0e04021010067000034780e0c82103c06700003038020843b0cc067000030d40e0082101006700003a380e0082103c0670000301e8d0082103c0670000301c2103c6d1bc067000032500e0082103c06700007008213f86f0e80670000301c0e040214800670000301c4d0402103c06700003038930082103c007
  | 7, 5, 8 => 0x15c01c650082103c067000032e40e2e02103c0670015c01c6500821244067000035f4680082119c0670000301c0e084b00b80670000301c106f42403c067001a001c0e0094303c067001a02e40e008a303c0670000301c0e3602103c58700007100020840f0183e70000301c02085e41bc06700003008380840f0cc0670015c00c100840f0cc0670000301c0e040214840670000301c0e2e80f0b806700003a3c0e0082103c067
  | 7, 5, 9 => 0x2800c07038021080f70000301c0e00a931c40670000303802084ab0cc0670000001c100900f0e8066000035c40e0080f220067000030381003c710cc0670000303802084aa0cc067000030b40e0082103c4170000703a920840f0e80670000344407008380840670000301c0e0081e03c0670000301c0e0080f5780670000301c990082403c0670000301c0e00a9103c0670000301c0e00821a400670000301c2c008210ec067
  | 7, 5, 10 => 0x301c0e2342703c0670000301c0203c60578067000070240e0087b080067000035cc02084040cc0670000301c100900f0183e70000301c0e0089f0800670000301c0e008520800670000301c020845c1bc06700003a540e0082103c0670003601c0e0082403c1d70002800c07038020540f70000301c0e009071c40670000301cf60402103c3e700007038640840f0181d70000301c020e0240100670000301c0e0840fa50067
  | 7, 5, 11 => 0x301c0e008290c40670000301c100840f0003e70000301c0e0402103c067000030d40e0082103c0670000301c0e008210104170000301d640402103c0670000301c0e5a00f0b80670000301c0e0851c4a80670000301c0e040212440670000301c400082103c3e70000301c0e009bd0800b70000301e990082103c0670000301c0ea602103c067000a001c0e008240800670000301c0ea5c2103c0670000301c0ea582103c067
  | 7, 5, 12 => 0x301c2c008a303c0670002800c07038020869c70000303802084b00cc0670000368c0e0081403c0670000301c100840f180067000030402103c6f0cc0670029b0240e0082103c067000070382403c2e0e80670000301e9a0082403c0670000301c025bc371bc0670000301c0e008de03c0670000000c07008240100660000301c0e084970ec06700003038022e80f0cc0670000301c0e008213140670000301c0e00821490067
  | 7, 5, 13 => 0x15c00c070402403c0670000301c0e0082103ea1700003a800e0082103c0670000301c0e008240ec06700007038400080f1c4067001a001c0e2e0a303c06700003038a20082103c067000d70240e0082108006700003a7c0e0082103c0670000703802084200e80670002800d71038020500f70000301c02085071bc0670002800c0e008210300f700007038780840fa780670002800c07038020842f700003a740e0082103c067
  | 7, 5, 14 => 0x3038025a00f0cc0670000301c0ea982103c0670002800c07038020ec7170000301c0e0a40f0b80670000301c0e0082103c4170012f01c650082403c06700003038020840fa940670000301ea40402103c0670000301c990082103c3070000301c100901203c0670000303802a8c2103c0670000301c2c0084c03c0670000301c020e0213700670000301c0e040213f80670000301c0e0840fa880670000301c020e02403c067
  | 7, 5, 15 => 0x7100020840f1bc0670000301c0e00aaa0840670000301c021642108006700003aa40e0840f0b80670000301c0e008242ac0670000301c02090040185870000301ea80082403c067000031400e0081203c0670000703802168210100670000301c0e008242a80670002801c0e008210103a70000000c0700824244066002a700c07038020840f70000301c0e1303b0180b70000301c0208424174067001fa01c0e00821080067
  | 7, 6, 0 => 0x301c0e0840faac0670000301c0e3600f1c406700003524680402103c06700009038af0082103c0670000301c65008240800670000301c0e4102103c06700c07038100500f0180b80000301c0e084044a80670000314c0e0082403c0070000301d73008240100670000301c0e0090e1c40670002800c07038021480f70000e0082403c330e80670000301c0e304210ec0670000301c0e084201b40670000e0085a2602103c067
  | 7, 6, 1 => 0x301c0e0085d1c40670000301c0e0fc710b80670000301c0e008242c00670000301c0e008210ec3070000301c100900f1bc0670000301c0e190210100670000301c0e4b42103c06700007038100843f0e80670000301c0e040214ac0670002800c0703802ab40f70000301c0e008210ec5770002800c07008210ec6f70000301c0e11c210100670000301d58008210fc3e70000000c070402703c0660000301c0e0840fab0067
  | 7, 6, 2 => 0x301c0e008420ec067000070d0020840f0181d70000301d73304210100670002835c09038020840f70000301c0e008b40fc0670000301c020850e1bc0670002801c0e0082103c3a700007038020848c0e806700007038020848b0e80670000301c025a0201bc0670000301c0e0082103cb27000b101c0e0082103c1d700003038020a40f0cc067000030b40e008210fc067000a000c070402403c067000074502103c6f0e8067
  | 7, 6, 3 => 0x30385b008210fc0670000301c102902403c0670000301c100840f9080670000301c02086041bc067000034440e040214c4067000035f4680402103c0670000301c0e09c0f0b80670002800c07008212a86f70000301c4d008210fc0670000301cd80840f1bc0670000301c100900f0180b70000301c0e008150ec0670000703802084feabc0670000301c0e0080fab806700007038021682103c0670000301c590840f018587
  | 7, 6, 4 => 0x301c020845d1bc0670000301c0e11c2103c0670000301c210fc2e1bc0670000301c0e008a303c5770000301c02040240fc0670000303810084200cc0670000301c68040211740670000301c0e0840fac40670000301c0e040214c806700007038020840fac00670001701c0e008210100670000301d69040211740670000301c0e6284c03c0670002800c0703a7d0843b70000303802260210fc0670000301c0e0840f4a8067
  | 7, 6, 5 => 0x32e40e0402103c067000030240e0082103c3070002800c07008590840f70000301c0e1902103c0670000301c0e2b0b403c0670000301c021ec080800670002801c0e008213f83a70000301c0e1ec200b80670000703802086b50e80670000301e540402103c0670000301c020900fad00670000301eb30082103c0670000301c02086311bc067002b201c0e0082103c0670000301c020e00f0180b70000301c0e00a4603c067
  | 7, 6, 6 => 0x301c0e2b0210100670000301c0e0080f1ac0670000314c0e0081503c0070000301c021648303c0670000301c0e0084c03c57700007038211303b0e806700007038020840fad8067000070380203c600e806700003038020fc710cc0670000301da60402403c0670000301c100900f018f570000301c0e00821318067000035c40e008140ec0670002800c070382103c6d700003038020840c0ec0670000301c340082103c1d7
  | 7, 6, 7 => 0x34780e0840faec0670001701c0e0082103c0670000000c070085201006600007264020840f0e8067002ba01c0e0082103c06700003038022602103c5870000301c020840fae4067000030b4020402103c0670000301c0e6204c0fc0670000301c0e0086c03c1d70000301c0e086b80b80670000301c0e00ab703c067000030380209c0f0cc06700007038021d82103c0670000301c0e008219480670002800c07194020900f7
  | 7, 6, 8 => 0x301c0e408210fc067000030940e0082103c0670000301c0e009bd0ec0b70000301c0e0081403c6e70000301c0e0090903c0b700003af40e0840faf006700003038021ec200cc0670000301c0e008520ec067000070402103c3a0183e70002800c07038020845c70000301c780402403c0670000a0240e0082108006700003008210fc6f0cc0670002800c070096803c6f70000301c0e0402103c6e7000070384000821080067
  | 7, 6, 9 => 0x301c34008210100670000301c0e00821af8067001a701c0e0082103c0670002800c0e0402103c33700007040210900f0e80670000301c0e0091c1c40670002800c07038025bc3770000301c0e040240800670000000c070402417406600c070381025c0f0180b80000301c0e7b49703c0670000301c0e2b02103c067001a001c0e040a303c0670000301c0e040630840670002601c0e0082103c06700003a68680082103c067
  | 7, 6, 10 => 0x301c0e040213240670015c01c100840f0e8067000034780e2602103c0670000301c0e008c203c067000d70240e008210ec0670000301c0e084d20b80670000301c0e00ac003c0670000301c0e3602108006700007038020843b0e8067000d700c07008240100670000301c0e0082103c3970000301cf8008240100670002800c07038020850770000301c0e0082403c1170000301c0e0ac210fc0670000301ebf0082403c067
  | 7, 6, 11 => 0x301c0e2e021b04067000070381003c710e80670010801c0e1e0210fc0670000703802084aa0e80670000301c0e040214dc0670000301d580080f1c43e70000301c0e0082903c3070000301c020851c1bc06700003478070402403c0670000301c0288c0f1bc0670000301c02084240100670000301c0e0086c0100670000301c0e0402119c0670008e01c0e0840f0b80670000301d730085201006700007008380840f0e8067
  | 7, 6, 12 => 0x3038020840fb08067000075cc02084040e806700003039382602103c5870000301c0e0843b1b4067000030b40e0080f1c40670000301c02164210ec067000070240e008201c40670000301c0e4e021010587000030381026c2103c0670000301c020903f1bc0670000301c340082103c0670000301c02085521bc0670000703802084ab0e80670000301c4d008211580670002801c0e100020840f700007194020840f018417
  | 7, 6, 13 => 0x301c0e008218940670000303802084d20cc0670000301c4d0080f1c40670000301da611c2403c067000030388d0840f0cc0670000301c0e040d403c0670000301c65008240ec0670000301c0e085620b80670000301ec60082403c0670000301dce0400f1c40670000301c0e008f708406700003038214702e0cc067000031a0020840fb140670000301c0e008b403c5f700007038020840fb12c3700053038020840f0e8007
  | 7, 6, 14 => 0x70402103c6f0e80670000301c0e009211c40670011105c0e008214c40670002800c07038100900f70000703802086c70e806700003038022600f1c40670008e038020840f0cc0670000301c0e0086c03c067000030385b0080f1c40670000301c0e008041c40670000301c020842424406700007038022e80f0e806700c07038020900f0000b80000301c0e008210105f7000039b00e0082103c067000035f468008210fc067
  | 7, 6, 15 => 0x2800c070082403c0470000301c025a03b1bc0670000301c0e084dc0b8db70000301c0e008c703c0670000301c0e0844c1a8067002ca01c0e0082103c0670002800c07038020850e7000030b4020840f1bc0670000301c0e00821b240670000301c0e084310b80670000702402084201bc0670000301d020840f0183e70000301c0f1c42e1bc0670000301c0e00821b200670000301c650082103c4170000703802084b00e8067
  | 7, 7, 0 => 0x301c0e0088903c067000035f4682b02103c067001a000c070382b03c0670000301d88008240100670000301da6008240fc0670015c00c07040211700670000301d690402101006700c07194020900f0180080000301c0e4e02103c587000032e40e008210fc06700007038020840fb340670000301c100842703c0670002800c07038d80840f70000301c022d00f1bc06700007b30020900f0e80670000301c0eb2c2103c067
  | 7, 7, 1 => 0x301c0e0082103c5f70000301c0e008911c40670002800c07038020845d70000301d14086311bc0670002800c07038210fc2e7000070380208420b400670000301db90082403c06700007038025a00f0e80670000301c0e00acf03c0670000301c02085211bc06700003008980840f1bc0670000703802b382103c0670000301c0e0402103d3d70000316c020840f1bc0670000301c02084041bc0670000301c6804021010067
  | 7, 7, 2 => 0x15c01c650402103c0670000301c020840fb4ad170000301c020900f2300670000301c0e0911c0b80670000303802084310cc067000030080f1c46f0cc0670000301c0e084b71b406700003038210102e0cc0670000301c0e008210fc6e70000301c100900f0fc0670000301c025bc380dc0670012f00c07008240100670000301c0e0084403c0670000301c025a0aa1bc0670000301c0e0080f1c406700003038100843b0cc067
  | 7, 7, 3 => 0x301c680402103c0670000301c02084911bc0670008e01c0e0082403c0670000301c0e0082103ed870000301c024a4240100670000301d690402103c0670000301c0e00ad703c0670000303802086d6b540670000301c0e0400f5780670000301c0e008243480670000301c0e450210fc0670000301c020900f63c0670000301c0e2342403c0670000303802084dc0ccdb70000301c0e00ad403c0670000301ed30082403c067
  | 7, 7, 4 => 0x703840008210ec0670000703802084fe0800670002800c0e008210fc3370000301d820840f0b8067002da01c0e0082103c06700007038020a40f0e80670000301c0e2e0210fc0670000301e7d0402403c0670000301c0e008fe1c4067001a001c0e008a30fc0670000301c0e084e00b80670000301e29040210800670000301d881300f1bc0670000301ed90082103c0670000301c020840f1bc0670000301c0e4080f1c4067
  | 7, 7, 5 => 0x301c02084520100670000301d020840f1bc0670015c01c650082103c4170022600c07b70020840f70000301d58008210803e70000301c0e0080503c067000030382103c2e0cc0670000301c024142103c0670000000c0704024010066000035240e5202103c0670000301c0e040213140670000703802168d403c0670000301c0e0ac0f1c40670000301c0e00821b6c0670010801c0e1e021144067000030d40e0402103c067
  | 7, 7, 6 => 0x301c2c0840f0b80670000301c0e008218f0067000030b40e008210800670000301c0e080710b80670000301c0e040240ec0670000301c100845d0183e70000301c0e008218ec0670002800c070082401006700007038020840fb7806700003038020540f0180070000301c02084fe1bc0670000703810084200e80670000301c0e0082103c4370000301c0e19021b7406700c07008100900f01813800c090380208420018008
  | 7, 7, 7 => 0x301c021a42103c0670000301c0e00824370db70000301c10084241740670000301c0e360210ec0670000301c0e0402103c4170000301c0e008240c40670000301c4d008210800670000301d140402103c0670000301c0e090040b806700007038020fc710e80670010801c0e1e00f1c40670000301c0e008b40800670000303802084e00cc0670000301c0e0092b1c40670000301c2b0840f1bc0670000301c0e6a02103c067
  | 7, 7, 8 => 0x301c0e008d40fc06700003038020841c03c0670000703ae00082103c06700007b7c0e0082103c0670000000c070402403c0660000301e120402103c0670002800c07038020851c7000090380208414080067000070380209c0f0e80670000301c0e2b02119c0670000301c0ea482103c0670000303802260210800670000301c0e008211e80670000301c0e0083c0800670000703840008ba03c067000030385b00821080067
  | 7, 7, 9 => 0x703ae31e02103c0670015c00c07040211740670000301c020852b1bc0670000301c0e00ae203c0670000301ee10082103c0670002800c070380237c0f70000301c0e5342103c0670000703802084860e8067000034440e009311c40670007c01c0e0082103c067000035f4680080f1c40670000301c210802e1bc0670000301c02040240800670008101c0e008210100670000301c0e0407b03c067000035f4680082103c5f7
  | 7, 7, 10 => 0x30b0020840f0cc06700007038021ec200e8067002e701c0e0082103c0670010801c0e1e0211a80670000301c0eb982103c067000b101c650082103c0670000314c0e008214380070000303802080710cc0670000301c100840fb940670000301c0e009321c40670000301c0e1344c03c0670000000c0e0081403c6e600007008210fc6f0e80670000301c0eb902103c0670010801c780840f1bc0670002800c07038020903f7
  | 7, 7, 11 => 0x7038020840fba80670000301d69040214c8067000070385a0402103c0670002801c0e0402103c3a70000301c0e6204c0800670000344402085311bc0670000703802086e90e80670000301c0e0405d1c4067000032e40e0080f1c4067000030240e3602103c0670000303802090040cc067000031780e040211740670000301c0e0900f0b80670000314c0e3602103c0070000301c0e3604f03c0670000301c0e0840fba0067
  | 7, 7, 12 => 0x34780e0c8210fc0670000301c0e008243800670000703802bc00fbbc06700003008210806f0cc067000ec00c070402103c0670000301c02085321bc0670002800c2d038020840f70000301c0e008210c43070002801c09038020842070008101c0e0082103c0670002800c070380f1c42e700007bb80e0082103c0670000301c100900f0185870000301c0e00821bb40670000703aec0082103c0670000301c0e00821bac067
  | 7, 7, 13 => 0x301d150082103c0670000301c0e408210800670000301c0e008e20900670002800c0e16c020840f70002800c07038020840470000301c100845d1bc067000032e4020840f1bc0670000301c0e0090a0540670000301c0e0080f1c46e70000301d14084041bc0670002800c07134020840f7000070380216821bc80670000001c400082103c3e60002800c07038022d00f70000301c02bc40f1bc0670000301d730402403c067
  | 7, 7, 14 => 0x301c100840f0743e7002f501c0e0840fbd00670000301c0e0840f0b85770002800c070840f0b86f70002800c07008100900f70000301c0e0083f57806700003038020900f0cc067000030d40e1902103c0670000301c0e4500f1c40670000301c0e00af303c0670000301c0e008271700670002800c07038020852170015c01c65008210fc0670000000c070404203c0660002800c0e008980840f70000301c0e00821690067
  | 7, 7, 15 => 0x301c0e0540f0b8067000070388d0840f0e80670008e038680082103c0670000301c0e1080f0b80670000301c0e040210fc0670000301c2c0082403c067000030d40e008210fc067002f600c07038020840f700007038214702e0e80670000301c020840f1bc6e70002800c0e0080f1c43370000301c0e0840f0b83070000301c0e2e00f1c40670000301c0e008631c40670000301c0e0ac210800670000301c0e77c3b1c4067
  | 7, 8, 0 => 0x301e160840f4a80670000301c0e0082103efc70002800c07039881300f70002800c07038020840f70000703802085560e80670000301c0ebec2103c067002fa01c0e0082103c06700003038c10840f0cc0670002800c07038020849170000301c0e008041800670000301d140840f1bc0670000301ef90082103c0670000301c0e00821be00670001701c0e0402103c0670000301c0e0082103ef770000703802084d20e8067
  | 7, 8, 1 => 0x301c02090201bc06700003bf40e0082103c0670000301cb80840f1bc067000036b4100840f0cc06700007024650082403c0670000301c0e0088303c0670000000c0711c2403c0660010801c0e1e0210800670000301c0e00821398067001a001c0228c0f1bc0670000301c0e008214580670000301c682b02103c0670000301c0218c211bc0670000301c0e008671c40670000301c0e008c91c40670000301c0e0082119c5f7
  | 7, 8, 2 => 0x3601c0e008210101d70000301c0e008210fc41700003c040e0082103c00700003038020840f0cc3070000301c0e00821c000670000301c100840f01aff7000035c40e0500f0b806700003038210300f0b80670000301c0e4e0d403c5870000301c0e0842f0b80670000301c0e009371c40670000301c99008210100670002601c0e0402103c067002fe01c0e0082103c06700003038020840f0cc5770002800c020840f1bc337
  | 7, 8, 3 => 0x3c100e0082103c0670000301c02084671bc06700003038021080f0cc0670000301c2c0082103c5770000301c0e087030ec0670000301c02084c91bc0670002800c0703802084fe70000301c02424240100670000301d170082403c0670000301d58008210ec3e70000301e730840f1bc0670000301c0e00821ad40670000301c0e0082103f0270000301c10084040183e70002800c07039020840f7000035f46800821080067
  | 7, 8, 4 => 0x14a00c53038020840f70000301c10084240100670000301c340081e03c0670000301c02085371bc0670000301c0e008219bc067000030b40e008210ec0670002800c070382b0840f70000301c0e0ec710b80670000301c0e00821c180670000301c0e042c003c0670000301c0e0844c0ec06700007038100843b0e80670000301c0e0080f18006700003038020540f0cc0670000301f050082403c06700c09038020843b018008
  | 7, 8, 5 => 0x301c0e0080fc240670000301c0e234211700670000301c990082103c06700003039ba0840f0cc0670000301c0e3742103c0670000301c4d008210ec0670000301da6008240800670000703802084dc0e8db70000301c0e00b0803c067000032e40e008210800670000301c0e0082103f0770000703802084310e8067000070080f1c46f0e80670000301c0e008b40ec0670015c00c2d0402103c06700007038210102e0e8067
  | 7, 8, 6 => 0x301c0e6f40f0b80b7000ec0240e0082103c0670000301c020e0210100670000301c105202403c0670015c00c07040210100670000301c340402103c0670002800c07038210802e7000030d4340082103c0670000301c0e040211140670000301c02050240100670000303802260210ec06700003038020842f0cc0670000301c0e3042403c0670000301c0e1480f0b8067000070240e0082141c067000030385b008210ec067
  | 7, 8, 7 => 0x1c340082103c1d60002801c0e008210fc3a70000301c100900f0800670002842007038780840f70000301cf80402403c0670002800c07038020852b70000301c210ec2e1bc0670000301e720082103c3e70000301c02040240ec0670000301c0e084480b80670000301c100840f0183e70000301c0e11c211180670000301c020900f5780670000301c023500f1bc0670003601c0e0082103c1d70003600c0700824010067
  | 7, 8, 8 => 0x301f0b0082103c0670000301c0e040041c4067000034780e0c80f1c40670000301c020402103c4170000301c0e7202103c067000030d40e0086c03c06700003038020ec710cc0670000301c02090040b80670000301c0e008210806e70000301c0e0080fc280670000301c0e0082403c5770002800c070082403c6f70000301e840840f1bc0670000703802168210fc0670000301d58008ba03c3e7000d700c070402403c067
  | 7, 8, 9 => 0x301c212a82e1bc0670002800d11038020853170000314c0e008210100070002800d7d1a0020840f70000301c0e0840fc345870000301c0e040211440670000e00821010330e8067000d70240e0840f0b80670000301c0e45021080067000070382103c2e0e80670000301c0e0082403c3070000301c0e008080800670000301c0e0843f4a80670000301c100842403c0670000301c020930c0100670000301c0e0406c03c067
  | 7, 8, 10 => 0x301c020e02103c0670002800c07038020853270000301c0e190210fc0670015c00c070402103c06700003c4007038020840f70000301f0f0082103c06700007038020840fc380670000301c0e2e02108006700003038021480f0cc06700003038020841403c6e70000301c0e6204c0ec0670015c01c650080f1c406700003038024682103c007001a001c0e008a30800670000301c02085750100670000301c0e11c210fc067
  | 7, 8, 11 => 0x3478320840f1bc06700003008210ec6f0cc0670000301c0e468210ec0670000301c100841203c06700003c4c0e0081403c0670000301c0e00821c480670000301c4d0084c03c0670000301c0e008f203c0670000301c0e0080fc440670000703802084e00e806700003038026f40f0cc0b70002800c0e008210803370000301c0e0081503c007000030385b008ba03c0670000301c0e008ba010067000075ec650082103c067
  | 7, 8, 12 => 0x30d40e0080f1c40670000301c0e0402103c5f7000031780e0402103c0670002800c07698020900f70000301da6008242300670002800c07038100845d70000301c0e00821c5c0670000301c590840f0b806700007038213f82e0e80670000000c070582103c0660002800cb9038020840f70000303802087160cc0670000301c0e0082103f1570012f01c650082103c0670000301f140082403c0670000301c10084041bc067
  | 7, 8, 13 => 0x301c0e0084f03c0670000301c02a440f1bc0670031a0240e0082103c0670001701c0e008210fc0670000e0082103c330e80670010801c0e0840fc640670000301c650900f0b80670000301c0e008c51c406700003038020302403c0670000301c0e408210ec0670000301c0e008240bc0670000301c0e008212ac0670000301c0e00821c600670000301c0e0400f1c40670000301c100840f9240670000301c0e008212a8067
  | 7, 8, 14 => 0x301c100840f4a80670000703802080710e80670000301c0e00b211c40670000301c0e0ac210ec0670000301c0e008209e40670000301c0e009680100670000301c0216421380067000070380228c0fc800670000301f1f0082103c0670031e00c0703802c740f700003008212a86f0cc0670000703b1c0840fc6c0670000301c0e008380dc0670000301c994e02103c0670000314c0e0082103c0070000301c0203d5e1bc067
  | 7, 8, 15 => 0x2800c07039140840f70000301c0e008212c00670000703802090040e80670000301c0e2b0210fc0670000301c0e0845c0b80670000301c100840f1bc067000030d4020840f1bc0670000301d6803c2e1bc0670000301c0e00821b1c0670000301c100844203c0670000301d880402403c0670000301e970840f1bc067000070b0020840f0e80670000301c380ac2103c0670000303a7d0843b0cc0670000301c0e008ba03c067
  | 7, 9, 0 => 0x11e01c0e1682103c06700028680070380228c0f70002800c070380218c2170000301ecc0082403c0670000301c020840fc940670000301c0e0080f1c4417000030382103c6d0cc0670000301c100840f01ad1700003008590840f0cc0670000e008213f8330e80670000301c0e008d40800670000301c0e040211a80670000301c0e0840fc900670000301c0ec8c2103c06700003038020840fc880670000301c02084c51bc067
  | 7, 9, 1 => 0x301c0e5bc370b80670010801c0e1e0210ec06700007008210806f0e80670000301c020909701006700003194020900f0cc06700007194020840f7840670002800c07038020902070002800c07038b80840f70000301f280402103c0670000301c0e0851c0ec0670000301c2d0402103c0670000301c0e008212dc0670000301c0e00821c9c06700007038020840fc980670000301e9a0082103c3e70012f00c070402403c067
  | 7, 9, 2 => 0x301c104a42403c0670000301c0e0843b30c067000d7038020840f61406700003038020840fcb40670000301c341902103c0670000301c0e008290100670023001c0e008a303c0670000301c0e085070b806700003038020840fcb00070000301c0e0096803c0670000301c0e00821cac0670032a00c070402103c0670000301c020903b1bc0670000301f290082103c0670000301c0e008211c00670000301c0e408ba03c067
  | 7, 9, 3 => 0x1c650082103c41600c07038101300f0180b80000301c0e0082103c9e70000301c0e7b44c03c0670000301c0e3045203c067000d70240e0082403c06700003038020845c0cc06700007039381682103c5870000301c470842403c06700007038020900f0e8067000030096803c6f0cc067000035f468008210ec0670002800c07038020846770000301c0e0080fcb80670000301c020840f1bc4170002800c0703802084c97
  | 7, 9, 4 => 0x11e2040e0c82103c06700003038025bc370cc06700007038400840f0b806700007038021680f1c40670000301c0e9f4240ec0670002801c0e0080f1c43a70000301c025bc240100670000301c0e040211e806700003038020300f0180b7000031400700824010067000034780e0c8210800670002800c07038020853770000301c021ec0f1bc0670000301c34008210fc0670000301c0e1906c03c0670000301c02090aa1bc067
  | 7, 9, 5 => 0x303b340082103c0670000303802085070cc06700007038c10840f0e80670000301c0e03c714a80670015c01c65008210800670000301c0e0086c0fc0670000301c0e0082903c0670033300c07038020840f70000301c020900401813700003038020840fcc80670000301da6008240ec067000030b40e0082703c0670000301f310402103c067000032e40e008210ec0670000301c020840fcc00670000301c0e00b2f03c067
  | 7, 9, 6 => 0x301c0e0080fcd80670000301c0e008270100670022600c070402103c06700007038020847f0e806700003aa40e0082103c0670000301c0e11c0f1c40670000301c0e0082103f3570002800c07038210ec2e7000a500c070402403c06700c07038020500f0181380000301c0e008205780670000301c0e0900f1b40670002800c07038023500f70002800c070402403c0670000301c021642403c0670000703802090fe0e8067
  | 7, 9, 7 => 0x301c0ece42103c0670000301c0e040210800670000301c0900824010067000030d40e008210800670000301f380082103c0670000301c0e008210ec6e70000301c0e4e0210fc587001ea01c020840f7a00670000301c0e0080f4000670000301c0e1900f1c4067000070085a0840f1bc0670000301c100900f0ec06700007038020840f0e85770000301c650080f18006700003038020840fcdc0670002801c020840f1bc3a7
  | 7, 9, 8 => 0x301c0e008241700670000301c020840f4cc0670000301c0e008210fc5f70033c0240e0082103c06700007038021080f0e80670000e100020840f0cc0670008101c0e0402103c0670000301c0e450210ec0670000301c0e0082103c1170000301c0e00821cec0670000301c0ece84c03c0670000301c2103d2a1bc0670000301c2403c040b806700007038020840f0e83070000301c0e0850e0b80670000301e6d0402103c067
  | 7, 9, 9 => 0x32e40e0084c03c0670000301f400082103c0670000301f3f0082103c0670000301c0e0845d0b80670000301c640840f1bc0670000301c383902103c0670000301c0e2e0210ec0670000301c0e00b3e03c0670001701c0e0080f1c406700003038026f40c03c0b7001a001c0e008a30ec067001a000c07008240100670000301c0e0083f1c406700007038020540f0e80670000301c470840f1bc0670000301c0208404cf4067
  | 7, 9, 10 => 0x301d69040210fc0670000301c0e0082121806700003038100900f0cc0670000301c0e2142103c0670000301c0e404210ec0670000301c0e450212a80670000301c990c82103c0670034400c07038020840f70000000c070080803c0660000301c0e0082103f4370000301c0e0082703c0670000301c0ed082103c0670002800c07038100840470002800d1e038320840f70000301c0e00b4103c0670002800c0e008210ec337
  | 7, 9, 11 => 0x7038029382103c1d70000301e160900f0b806700003038020850e0cc0670000301c0e2b00f1c406700007038020840f3ac0670000301c020843f1bc06700171038020500f0e80670002857007194020840f70000301c0e2b02103c5f70000e008210300f0e80670000301c68040210fc06700007038020842f0e80670000301c0e0082441c0670000903802084200180070000301f450082103c0670000301c0e00821080417
  | 7, 9, 12 => 0x3444070082401006700003d2c07038020840f7000030d40e0082122c06700007038020ec710e80670000301c0e00821ba40670000301c0e0080fd2b4970000301c0ed202103c0670000301c340086c03c0670034701c0e00821080067001a001c0e0080fd1806700003038d80840f0cc0670001701c020840f1bc06700007038026f80f0e80670000301c02084aa7600670002800c070380203d5e7000030082403c040cc067
  | 7, 9, 13 => 0xa00301c020900460000000c0e0081503c00600007038400082403c0670000301c02090041c40670000301c0e00821ae00670000301cac0840f1bc0670002800c0703802084c5700007b30020840f9080670002800c07038100840f70000301c0e00a0e03c06700003038020845d0cc0670000301c0e0402123006700003038210fc2e0cc0670002800c35038020840f7000030b40e2342103c0670000301c0e0402122c067
  | 7, 9, 14 => 0x7038026f40f0e80b70002801c0e008210803a700007038020840fd4406700003478990c82103c0670000303a100840f0cc06700007038021480f0e80670000301c0e234210100670000301c0e008d40ec0670000301c02086be1bc0670008e01c0e008b403c0670000301c0e00821d400670000301c0ed3c210ec067000035b0680082103c06700c0e008140900f0180080002800c07038020874e70000301c0e0840fd374c7
  | 7, 9, 15 => 0x301c0e83c2103c0670000301c0ed582103c0670000301c100840f0184170000301c0e00821d54067000070240e008212440670000301c0ed502103c0670000301c0ed4c2103c0670000301c340080f1c406700007008210ec6f0e80670000301c0e008451c406700c070380225c0f0181380002800c07038020903b70000301c0e00821d480670000301c0e4516803c0670000703802168210800670008e01c0e00821010067
  | 7, 10, 0 => 0x3038020840fd735b70000301c0e008244380670000301c0e11c210800670000301c0e0096f1e40670002800c0703aa60840f70000301c0e008ba4dc0670000301c0e008244340670000301c0e008213400670000000c07040240fc0660000301c0e0400f1800670000301c0e2542103c0670000301f5a0082401006700359d6007038020840f70000301c020840472406700009038020840fd5c0670000301c0e084204a8067
  | 7, 10, 1 => 0x301c0e008511c40670000301c100900f4c40670002800c07038021ec0f70000301c0e008920ec0670000301c0e190210800670000301c0e0851c0b806700007008212a86f0e80670000301c0e3602403c0670000301c02090dc0100670000301c0203c041800670000000c07008242300660000301c0e084971740670000301c0e0082103f5d700003038020c82103c3070000301c0e07c2103c0670000301c0e0090f03c067
  | 7, 10, 2 => 0x34780e0c8210ec067000070385a0840f0185870000703a7d0843b0e80670000301c0e008212740670000301c020900f4640670000301c990402103c0670000301c0e008213480670000301c0e2342103c0670000301c0e0504c0ec0670000301c020840fd780670000301c02084451bc067
  | 8, 0, 0 => 0x301c0e0082103e1701a00000c070380203c371c4068001a000c07038020843f01a00000c07038020876003c0680000301c0e009db0840401a00000c0703802bc02103c0680000303802086d603c3301a00000c0703b5f0082103c0680000301c0e0082103ec401a00001c0e008210900f0e80680000301c0e0840f0fc2e01a00000dcb01c0e0082103c0680000301c09038020843f01a00000c070082103c2e1bc0680000023807038020840f019c0000c07038100840f1b4068
  | 8, 0, 1 => 0x301c020840f0dc6f01a0006800301c0e0096f03c0680000301c0e008213bc2001a00000c07038024682103c0680000000c07038100843b019c0000c07038650082103c0680000314c07038020840401a00000c0703865008212440680000301c0e008210a40f01a00000c0703a7d0840f0b80680000347807038020900f01a00000c07039880084c03c0680000301c0e00b630840f01a00057007038020840f0e80680000301c0e0082103c06d8a00000c07d840e0082103c068
  | 8, 0, 2 => 0x301c0e0082103de801a00000c07038400082103c0680000344407038020843f01a00000c07038020840fbbc068000035c407038100840f01a00000c077380e0080f1c40680000301c0e3d8100840f01a00000c07038024082103c0680000000c0703802084dc36dc0000c070380276c2103c0680000301c0e008216340f01a0000000301c0e008210c40670000000c070080f1c46f019c000a00301c0e008210ec0680000000c07038210102e019c0000c0e0082103c3f0cc068
  | 8, 0, 3 => 0x301c0e008210300f01a00000c0e9f4020840f0cc0680000314c07038020840f01a00000c070380208414080068000000a00301c0e008210fdc0000c07038020843f1c40680000301c0e00b640840f01a00001c0e0082103c6f0e806800c07038020402103c0602e40000c07039ed0082103c0680000301c0e0082b0840f01a00000c0e4e0022602103c0680011105c07038020840f01a00000c070380250c2103c0680000301c0e0402103c0600200000c070393800821010068
  | 8, 0, 4 => 0x301c0e00b660840f01a00000c0703868008210100680000301c0e008210802e01a0000000303802084040cc0670015c00c07038020845c01a00000c075a40e008210100680002800c07038020840f4c600000c07d940e0082103c0680000000c070382103c2e019c0000c07038020842703c06800007038020840f0e80602e00000d1e01c0e0082103c30800003038020840f0ce0c01a0000d80301c0e00821080068000a001c0e0082103c3a01a00000d7101c0e0081403c068
  | 8, 0, 5 => 0x301c0e0082103f2c01a00001da6038020840f0e80680036700c07038020840f01a00000c07038020840f30c0680000301c0e008213703f01a00000c07038020900f0fc0680000301c0e00821c740f01a0000000301c0e008213800670000301c0e0087b0842001a00000c0e0082103c33b540680000301c0e4e0020840f01a00000c07038020840f2200680010801c0e008780840f01a00000c07038025bc0f1c40680000301c0e008215f00f01a00000c07038020851c03c068
  | 8, 0, 6 => 0x301c0e9f4020900f01a00000c075cc0e0840f0b80680000301e29038020842001a00000c070240e0080f1c40680000301c0e1a0020840f01a00000c075600e008210fc0680000000c0e0082103c33019c0000c070382103c2e01858800003da007038020840f01a00000c070380203f4a1c40680000301d69038020840f01a00000c070096f0840f1bc0680000301c0ece8020840f01a000c780301c0e0082103c0680000301c0e008214b80f01a00057007038650082103c068
  | 8, 0, 7 => 0x301c0e0082103c06daa0000000301c0e00824010067001a000c070380203c7101a00000c07038020840fa780680000000c070b0020840f019c0000c0703802084040181d80000301c0e008100845d01a00001c0e008780840f0e80680000000c070380208071019c000a03600c07038020840f8000d701c09038020840f01a00000c07038020840f8200680003600c07038020848b01a00001c09038020840f0800680000301c0eda4020840f01a0000a00301c0e008210500f8
  | 8, 0, 8 => 0x301c0e0082103c06db600047807038020840f0e80680000301c0e0082103c0607600000c0e6c0020840f0cc0680000301c0e0082103ed001a00000c07039140082103c0680000301c0e0082103f5c01a0006800301c020840f1bc068000035cc0e0082103c3301a0000000301c02084201bc06700003038020840f0cc0616200000c07038020840f01b6c80000301c0e00821dac0f01a00000c07024020840f1bc0680000301c0e00a710840f01a0000a00301c0e0082103c2e8
  | 8, 0, 9 => 0x301d580082103c060fa00000c07038020840fb940680000301c0e008320840401a0000002800c070380203c7170000301c0e008210fc06dbe00000c07039010082103c0680002800c07038020840f0de0004200301c0e0402103c0680000301c0edb8020840f01a00000c07038020843f01800800003444070380203c7101a00000c078580e0082103c0680000301c0e008b80840f01a00000d7101c0e008210fc0680000000c07038020900f019c0000c078480e0082103c068
  | 8, 0, 10 => 0xc07038020840f15dc006dc0301c0e0082103c068000000a00301c020840f1bdc0000c070082103c711bc0680000301c0e0082403c0616200000c07038026a42103c0680000301d69038020853201a00000c07038100840f0cc0680000301c0e008213f80f01a00000d1101c020840f1bc06800003dc007038020843b01a00000c0703adc0082103c0680000301c0e0082103ef401a0000000301c0e3042103c0670000301c0e0096f0842001a000bd40301c0e0840f0b8068
  | 8, 0, 11 => 0x301c0e0082103ed201a0000000301c0e0084203c0670000301c0e008210ec2e01a00000c070240e00821080068000038e4070380203c7101a00000c0703802d3c2103c0680000301c0e008320840f01a00000c07038100840f0e80680000301c0e008dc03c7101a0000000301c0e0082103c3070000301d73038020900f01a00000c07038020840f0005880003600c07038020843b01a0003b00301c0e0082103c0680000301c0e008210503b01a00000c07038020840f9a8068
  | 8, 0, 12 => 0x301c0e040211300f01a00000d4901c0e0082103c0680000301c02084dc03c6f01a00000c0703802085b303c0680002800f5801c0e0082103e0006800301c0e008210800680000301d73038c10840f01a00001c0e0082103c3f0e8068000035f407038020840401a00000c075600e0080f1c40680000301c0e0082103c1d0fa00035c0301c0e0840f0b80680000301c0e0402128c0f01a00000c070382103c200b80680000000c07038020540f019c0000d7d01c0e008b403c068
  | 8, 0, 13 => 0x3038020840f0803301a00000c070380255c2103c068000036b40e0082103c3301a00000c07038026f4210100680000301c0e008100840401a00000d1e038020c82103c0680000703a7d0082103c3a01a00000c07560020840f1bc0680000301c0e009bc0840f01a00000c0703b710082103c0680000301c0e008141300f01a000000035c40e0081403c0670000000c0e008210300f019c000000301c0e008210bc0670002800c07038025bc2103e00000c09038020841403c068
  | 8, 0, 14 => 0x344407038020842001a00000c07dd40e0082103c06800003dd007038020840f01a00000c07038100840f1740680000301c0e0082103c06bfe0009f02800c07038020840f80000001c0e008210103a019c0000c07038020840fc8006800003dcc07038020840f01a00000d7d01c0e0082103c0680000000c07038020ec71019c0001c0e0082103c3aabc0680000301c0e00b720840f01a000c680301c0e0082103c068000d700c0e0082103c3301a00000e5f01c0e0082103c068
  | 8, 0, 15 => 0x301c0e008210900401a0000a1a000c07038020840f80000301c0e008100840f01a00000c070380203c710180080000000c07008210ec6f019c0000c07039880840f0b80680000301c0e008210ff7601a000d640301c0e0082103c0680000000c07038026f40f02dc0000c0703938008d403c068000000a00301c0e00821081c0000d7101c0e0080f1c40680000301c0e008210807101a0000000301c0e0085203c0670000301c0e00821010060fa0000a00301c09038020840f8
  | 8, 1, 0 => 0x301c0e008210fc3301a00000c07038020840f0740b80000301f77038020840f01a00000c07038020840f0183e80000000c07008212a86f019c0000c070380218c2103c068000035c4070082103c6f01a0005700301c0e008210100680000301c0e0d0020840f01a000000d70240e0082103c0670023000c07038020840f01a00000007038020840f0e80670000301c0e194100840f01a000570030b40e0082103c0680000301c0e009bd0840f01a0004200301c0e008210fc068
  | 8, 1, 1 => 0xc07008590840f019c0000c07038025bc210ec0680010800c07038780840f01a0000000703802084fe0e80670000301c0e7b4100840f01a00000c07038020842403c06800003039880082103c3301a00071c2800c07038020840f80000301d73038021480f01a0000a00301e7b038020840f80000000c0703a7d0843b019c0000c0703802084dc080068000d700c07038020900f01a00000c07038020900f0800680000301c020840f1bc0600200000c07038f80082403c068
  | 8, 1, 2 => 0x301c0e0082103f0d01a0005700301c0e0082103c0680000301c0e0082128c3f01a00001c0e0082103c3a0185880000000c07194020900f019c000a00301c0e0082103c71800007038021e02103c060760000a00301c0e009b60840f80000301c0e638020840f01a00000c070096f0e02103c0680000301d58038020842001a0000000301c0e0840f1b40670002800d1101c0e0082103e00000c0703802628210ec0680000301c0e008210fc3a01a00000c5301c0e0402103c068
  | 8, 1, 3 => 0x301c0e008216100f01a00000c070240e008210ec0680000301c0e008210100602e0000000301c0e008211700670000000c070096803c6f019c0000c07038020840f92406800007038020840f0e96601a00000c07039380402103c0680000301f78038020840f01a00000c07038020844c0fc0680002800c070382103c2e01a0002800301c0e008210100680000301c0e008210106f01a00000c07038020840f9780680000301c0e008210480f01a00001d73038020840f0e8068
  | 8, 1, 4 => 0x301c0e0082103c6f01a00000c07038680402103c0680000301c0e008211080f01a0004200301c0e008211440680000301c0e620020900f01a00000003038100840f0cc0670000301d69038100840f01a0000000301c0e0096f0dc067001a000c07038020843b01a00000c07038020840f4a80680002800c0703802084dc03e00000c07038020840faec06800003cf007038020840f01a00000c07de40e0082103c0680000301c0e0082103c061ba00000c070382103c3b0b8068
  | 8, 1, 5 => 0x12f00c07038020900f01a00000c0703802084200180080000301c0e0082103c0602e00000c07038780844c03c0680002800c075600e0082103e00000c07038021902103c0680000301c0e0082103c06b460000a003038020840f0cc068000035c407038020842001a00000c07038100840f018db800c070240e0082103c060024002800301c0e0082103c0680000301da6038020840401a0000000301c0e0082141c0670000301c0e008470840f01a00000c07038020841503c068
  | 8, 1, 6 => 0x1c0e100020840f019c0000c07038022602103c068001a000c070380228c0f01a0004200301c0e0080f1c40680000301c0e16c020840f01a00000c07038020840f940068000035c40e008210500f01a0009740301c0e008210100680000301c0e6782103c2e01a000ca80301c0e0082103c0680000301c0e0402103c0401a00000c0e0082103c3b0cc0680000301c0e0080f1c63801a00000c07038022902103c0680000301f28038020840f01a00000c070b40e0082103c068
  | 8, 1, 7 => 0x301c0e0080f1c43301a00000c07038100840f0181d80000301c0e0082103c0679a0000002800c07038020843b70000301c0e008210ec7101a0006800301c0e0084c03c0680000301da6038020840f01a00000c076640e0082103c0680000301c0e0082103c063d600000d1101c0e008210ec0680000301c0e194020843f01a00000c07038025102103c0680000301c0e009290900f01a00000c0e008210500f0180080037a00c07038020840f01a00000c07038021e021010068
  | 8, 1, 8 => 0x301c0e0840f0b99d01a0000000301c020900f0100670000000c07038020850e019c0000da301c0e0082103c0680000301c0e008211480f01a0009740301c0e0082103c0680000301c0e008213140f01a00000c07cc40e0082103c0680000301c0edf0020840f01a0000000301c0e0402403c06700007039380085a0840f01a00000c07038022b02103c0680010800c070082103c6f01a00000c0703ae30082103c0680000301c0e0082103f7b01a00000d7d01c0e0082119c068
  | 8, 1, 9 => 0x301c0e0082403c3b01a00035c07038020840f0e80680000301c020840f1bc3301a00001c0e0082103c200e80680022600c07038020840f01a0000a00301c0e0082103c0080000347807038020840401a00000c5301c0e008210fc0680000301c0e0080f1c43a01a0000000301c0e3602103c0670000301c0e008780840f01a00000c07038020840fd5c0680000301c0e404100840f01a00000c07038026f42103c0b80002800c07038020900f01a0000a0035c407038020840f8
  | 8, 1, 10 => 0x301c0edf8020840f01a00000c07194020840f0183e80000301c02084a303c6f01a00000c07038320402103c06800003038020840f0cdaf01a00000c075600e008210ec0680000301c0edf4020840f01a00000c0703938008210fc0680000301c0e0840f4c42e01a00000c070082103c6f0e80680000301c0e0084c03c7101a00000c079b40e0082103c0680000000c07038020845d019c000000301c0e0843f0b80670000301c0e008213703b01a00000c070380228c0f1c4068
  | 8, 1, 11 => 0x15c00c07194020840f01a0004200301c0e0082108006800003038026502103c3301a00000c0703a720082103c0680000301c0e4e0020840f16200000c0e0082103d310cc0680000352407038100840f01a000e000301c0e0082103c0680000301c65008210900f01a00000c0703868008210fc0680000301c020844c03c6f01a00000003038020843f0cc0670000301d69038020843f01a000dfc0301c0e0082103c0680000301c0e0082103db501a00000d1e01c0e0082103c068
  | 8, 1, 12 => 0xd700c07038020850701a00000c07039c30082103c0680000301c0e008210803301a00000d7d01c0e0402103c0680000301c0e1940203c7101a00000d7101c0e008210ec0680000301c020840f1bdd801a00000c0703802086d603c0680000344407038020853101a00000d7d01c680082103c0680003600c070382103c2e01a00000c07009680840f1bc06800007039880082103c3a01a00000c07038210500f0b80680000301d58038022e80f01a00000c07039140840f1bc068
  | 8, 1, 13 => 0x3600c0e0082103c3301a00000c0e008210500f0cc0680000301c0e008210803a01a00000c0703802087810ec0680000347807039380840f01a0000000301c0e008240fc0670000301c68008100840f01a00000c07038020843f0181d80000301c0e0098d03c7101a00000c075a4020402103c0680000301c0e9f4020840401a00000c072e40e0082103c0680000301c0e0082103c061060000000301c0e008214700670000301c0e0096f0843701a00000c07038020843b018008
  | 8, 1, 14 => 0x301c0e9f4020840f01a000000070240e008210800670000000c070380f1c42e019c0000c07038020844c0800680000301c0e0840f0dc2e01a00000007038100840f0e8067000284200301c0e0082103e00000c09038020840f01800800003038020840f0b83301a00000c07038990082103c0680000000c07560020840f0f9c0000c5301c0e0080f1c40680000301c0e0082403d3101a00000c0703802084a30800680000301c0e041bd0840f01a00000c07194020840f1bc068
  | 8, 1, 15 => 0xc070380208404019c0000c07039380080f1c40680002800c07038020840f0ce00000c5301c020840f1bc0680014e00c07038020840f01a00000c07038020840f7bc0680000000c07134020840f019c000000301c0e008b403c0670002801c0e0082103c3a01a00000c07038020840f8b80680000301c0e0082103e0c01a00000c070082103c6f7a006800003d1c07038020840f01a00000c07038024242403c0680000000c2d038020840f019c0000c07038100840f0183e8
  | 8, 2, 0 => 0x38400c07038020840f01a00000c075900e008210ec0680000301c020842403c0401a0001f80301c0e0082103c0680000000c070840f0b86f019c000000301c020402403c0670000301c0e008320843f01a00000c07039f30082103c0680000000c070380208521019c0001c0e0082103c3b0e80680038300c07038020843b01a00000003038022602103c0670000301e9a038020840f01a00000c07038100842403c0680038200c07038020840f01a000000030385b0082103c067
  | 8, 2, 1 => 0xc070380208491019c0000c07038020900f0b80680000301c0e0080f1c40636e0000a00301c0e0082128c0f80000301d380082103c6f01a00000c07038680080f1c4068000be00c07038020840f01a000000030380203c710cc0670000301d690380203c7101a00000c07038021682103c0680003600c07038020900f01a00000c07038020e02103c0680015c00c07038100840f01a0000a00301c0e0082103c3a800003038020840f0dc3301a00000c07038020502403c068
  | 8, 2, 2 => 0x7038020840f0e806b0e00000c071a0020840f1bc0680000301c0e008215d40f01a000000030082103c6f0cc0670000301c0e194020842001a00000c070380203c041c40680000301d690082103c6f01a00000d5b01c0e0082103c0680000301d73038020840401a0000a00301c0e008211300f80000367007038020840f01a00000c0703802084040185880000000c07039881300f019c0000c07aa00e0082103c0680000000c07038020840f019c0000d11038020840f018008
  | 8, 2, 3 => 0x301c0e0840f0b806d3200000c070082103c041bc0680000305c07038020840f01a00000c07038020840f5680680010800c07038020843b01a00000ebd01c0e0840f0b8068000a000c07038100840f01a0000000301c0e008213f80670000301c0e00b850840f01a00000c07038100840f1bc068000035f407038020843f01a0000000301c0e4082103c0670000301c020840f1bc0636e00000c07038020840fb140680015c00c07038020840f10600000c070396f0840f0b8068
  | 8, 2, 4 => 0x301c0e008100843f01a00000c07038020843b0cc068000035f407038ac0840f01a00000c07039b00082103c0680000301c090382103c2e01a00000c5301c0e0082108006800003e1807038020840f01a00000c075cc0e0082103c0680000301c0e040a40840f01a00000c0703802084c50180b80000301c0e0082403c3701a00000c07038100840f0180b800003038020840f0ce4701a0000000301c0e0ac2103c0670000301c0e0082103c0616200000c070380203c710181d8
  | 8, 2, 5 => 0x42007038780840f019c0000c076980e0402103c0680000301c0e0082103c068d60000000301c0e008214ac0670000301c0e0402103c063d600000c070082103c6f0181d80000301d140082103c6f01a00000c07038020840fad00680000000c07038210802e019c0000c07038020840f5980680000301c0ee20020840f01a00000c0e0096f0840f0cc0680000301c0e009bd0843f01a00000c07e1c0e0082103c0680000301c0e0081403c0602e00000d1e01c0e0c82103c068
  | 8, 2, 6 => 0x301c0e0082128c3b01a00000c07e300e0082103c06800007038020840f4c43a01a000e2c0301c0e0082103c0680000301c0e00b8a0840f01a00000c07038020909703c0680000301c0e4e0020842001a00000c07038020843f0183e80000301c0e008210ec3a01a00000c0703b890082103c0680002800c07038650082103e00000d1101c0e0096f0840680000000c070082403c6f019c0000007038020843f0e8067001a000c070382103c2e01a0002c40301c0e0082103c068
  | 8, 2, 7 => 0x301c0e0840f0babc01a00068003038020840f0cc0680000301c0e008218140f01a00000c0703868008210800680000301c0e008211303b01a0000000303802084200cc0670000301d69038020842001a00000c07038020c80f1c40680000000c070380208532019c0000c07038780402103c0680000301c0e008210903f01a00000c070d40e0082103c068000030240e0082103c3301a000000034440e008214c40670000301c0e0080f1c66a01a000000035f4680082103c067
  | 8, 2, 8 => 0x301c0e0840f1c42e01a00000c07038025bc213700680000301c0e0082103c06d2600000c0703abf0082103c0680000301c0e0096f0900f01a00000c07038020840fd180680000314007038020900f01a0000000301da60082403c06700003444070382103c2e01a00000c07039380840f0185880000000c07038100845d019c0000c07038020847903c0680015c00c07038020843f01a000000032e40e0082103c0670000301c0eda4020842001a0000a00314c07038020840f8
  | 8, 2, 9 => 0xc07038020841403c060fa4000000301c0e0082103c6e70003601c0e0082103c3a01a00000c070082103ed21bc0680038e00c07038020840f01a00001c0e008210500f0e80680000301c020402103c060fa00000c0703802084b403c068000d700c07038020840401a00000c07038020900f0181380000301c0e0082103c0617e0006800301c2c0082103c0680000301c020c82103c6f01a0000002800c070382103c2e70000301f8d038020840f01a000bd40301c0e0082103c068
  | 8, 2, 10 => 0x301c0e008210fc6f01a0000000301c0e00863084067000035f4070380203c7101a00000c0703802084200181d8000035f407038020840f17e00000d11038020840f0cc0680038f00c07038020840f01a00000c070240e0082403c06800007038020840f0b83a01a00000c07008100842403c0680000000c07039140840f019c0000c07038020846103c0680002800c07038020871d03e00000c07038020840f6140680002800c07039380082103e00000d1e01c0e0402103c068
  | 8, 2, 11 => 0x2800c07038680082103e00000c07038020840fcf40680015c00c07008100840f01a00000c0703b900082103c0680000301dad038020840f01a0000002800c0e0082103c3370000301c0e3e0020840f01a0000a00301d69038020840f800003038020840f1c43301a0000000301c0e00824080067000a000c07038020843f01a00000c07038213700f0b80680000000c07038b80840f019c00c782800c07038020840f800000680070380228c0f019c0000c07038025202103c068
  | 8, 2, 12 => 0x301c0e009bd03c7101a00000c07038020400f1c40680000301c0ee44020840f01a00000d7d01c020840f1bc0680000301c0e00a1e0840f01a0000000301c0e0082119c0670000000c0703802084c9019c0000c075600e0840f0b80680000301c0e620211300f01a0000a00301c0e0082103cdb80000301da6038470840f01a0006800301c0e0082403c0680000301c0e008210fc0602e00000c0703865008210ec0680000301ec6038020840f01a00035c0301c0e0082103c068
  | 8, 2, 13 => 0x301c0e0080f1c4060fa00000c5301c0e008210ec06800003038020840f0cd9301a00000c0e008213700f0cc0680000301c0e620020840401a000000070380203c710e80670000366c07038020840f01a00000c076980e008210fc06800c07038650082103c060024000000301c0e008214dc0670000301c0e0096f03c0602e00000c076204d0082103c06800007038020840f0dc3a01a00001ecc038020840f0e80680002800c07038020840f012000e480301c0e0082103c068
  | 8, 2, 14 => 0x1c020840f1bc3a019c000002800c07038020900f70000301c0e0082403c7101a00000d58038020840f0cc0680000000c07038210ec2e019c000a00301c0e0082103c1d8000034440703802084dc01a00000c07038100840f0fc0680000301c0e008320842001a0000000301c0e008d403c0670000344407038020900f01a00000c07009bd0840f1bc068001a000c07038020840f15e00000c07008100840f1bc0680000301c0e0082403d2801a00000c07039b90082103c068
  | 8, 2, 15 => 0x301c020842403c6f01a000e540301c0e0082103c0680000301c0e0082103dc901a00000c070382103c2e0180080000301d7b038020840f01a00000c0703a7d0402103c06800003e5007038020840f01a0005700301c0e0080f1c4068000035c4070382103c2e01a00000c07039880082103c0680000301c0e4e0020843b01a00000c070082103c6f0183e80000301c0e0082103d8f01a00000c07b4c0e0082103c0680000301c0e008780843f01a00000c0703b930082103c068
  | 8, 3, 0 => 0x35f407038020842001a0000a00301c0e008210100680000347807038020843f01a00000c077480e0082103c0680015c00c070082103c6f01a0006dc2800c07038020840f80000301c0e0844c03c3b01a00000c0703802090dc03c0680000301c0e1a0020843b01a00000f9601c0e0082103c0680000000c070381008404019c00000034780e0c82103c0670000000c0e008210ec33019c0000c075a40e008210ec0680002800c0703adc0082103e0004bc0301c0e0082103c068
  | 8, 3, 1 => 0xc35038020840f019c0000c07698020842403c068000a000c070380203c7101a00000c0a01c0e0082103c0680000301c0ee5c020840f01a00000c070380203c711bc06800003038020840f0cc0600200000c8101c0e0082103c0680000301d58038020900f01a00000c076d00e0082103c068000035c40e0082103c3301a0000000301c0e0080f5780670002800c07038020c82103e00000c07038024a42103c0680000057007194020840f019c0001c0e0096f0840f0e8068
  | 8, 3, 2 => 0xc070240e0082103c060fa40000d1e01c0e1e02103c0680000301c0e008210ec0607600000c070380203c71630068000a500c07038020840f01a0000a00301c0e0082103c0680000301c0e0082103de101a00001c09038020840f0e8068000000000301c020900401980000c07038020840f7800680000301c0e009bd0842001a00000c0703802040210800680000000c0703802084c5019c0000c070380203c710180b8000030240e1a0020840f01a0000000301c0e0402103c067
  | 8, 3, 3 => 0x301c0e0402103c061620000a0035f407038020840f8001a001c0e0082128c0f01a0000000301c0e0082103c4170000301c0e00b990840f01a00000c076980e0080f1c40680000301c020840f1bc0602e00000f1301c0e0082103c068001a001c0e0082103c3a01a00000c07038020840f01b9880000301c020840f1bc06b4600000c0703802084200183e80000000c07038020903b019c002800301c020840f1bc068000038f407038020840f01a0000000703802084200e8067
  | 8, 3, 4 => 0x2800c07038026f42103e0000a00301c0e008100840f8003590a00301c0e0082103e000e6c0301c0e0082103c0680015c00c07038020842001a00000c07038021e00f1c40680000301da60082103c6f01a0007a80301c0e0082103c0680000301c0e0082103cab01a00000c07038020900f0180080000301c0e00821e680f01a00000c0703802084aa03c0680000000c07038021ec0f019c0000c075cc0e0402103c068000035c407038020900f01a00000c070380208424080068
  | 8, 3, 5 => 0x2800c07038020840f0fa00000c07008780840f1bc0680039d00c07038020840f01a00000007038021682103c0670000301c0e0b0020840f01a0004200301c0e0840f0b8068000000a007038020840f0e9c0000c07e700e0082103c06800007038020840f1c43a01a00000c07038020840f2c00680000301c0e9f4020843f01a00000c07038020c8210ec0680000301c0e0082103c06b0e0000d807038020840f0181d80011101c0e0082103c3a01a00000c07038026782103c068
  | 8, 3, 6 => 0xa000c07038020842001a00000c0703802e7c2103c0680000301c0e008210806f01a0000a00301c0e008210900f80026b00c07038020840f01a00001c0e0082103c3ac6c0680003600c07038020840f07600000c070382103c2e0cc06800003478070380203c7101a00001c09038650082103c0680000000c07038470840f019c0000f9e01c0e0082103c06800003038020840f0cc06d6e00000c0703802084d403c0680000301c0e008780846a01a0000000301c0e0840f4a8067
  | 8, 3, 7 => 0x301f05038020840f01a00000c070382103c2e0e80680000301c0e45c020840f01a0000a15c00c07038020840f80000301c0e62002084c901a00042003038020840f0cc0680000301c0e008210800602e00001c0e008213700f0e80680000301c0e0088d0840f01a00000c07038020851c0b80680000301c0e0082103d9d01a00000c07038020840f019fb80000301c0e0082103daf01a0000000301c0e1902103c0670000301fa0038020840f01a00301c09038020840f0180b9
  | 8, 3, 8 => 0xc07038ac0840f019c0000c07038105202103c0680000301c0e008210500401a00000c07038211300f0b80680000301c0e009940840f01a00000c07039df0082103c0680000301da6038020842001a00000fa101c0e0082103c0680000314c0e0082103c0600200000c07038020900f180068000075600e0082103c3a01a00000c070382128c0f0b80680000005c07038020840f019c0000d7d01c0e008210ec06800003478070082103c6f01a0000000301c0e008210fc067
  | 8, 3, 9 => 0x301c0e0840fd342e01a00001c0ec70020840f0e8068000282800301c0e0082103e00000c0703802084040b80680000301c0e008210fc061620000a00301c0e0082103c6f8000d700c07038100840f01a00000c0703802087a203c0680000301c0e0402103c2001a00000c0e0082103c330e80680000301c0e009bd0843b01a00000c07038020840f3bc0680000301c0e008214240f01a00000c0703802040210ec0680000301c0e0082103d5e01a0000d80301c0e00821010068
  | 8, 3, 10 => 0x3600c07038020840f01a00000c07038020841403c06800003038020844c03c3301a0007e803038020840f0cc0680000000c070082109004019c0000c07038020843b0183e80010800c07038020900f01a0000a00301c0e0082103c0b80002800c07038020840f71a00000f7001c0e0082103c0680000301c0e0080f0fc7101a00000c07038020870c0100680000301d73038020843f01a00000c07038021e0210800680000303802084a303c3301a00000007038020843b0e8067
  | 8, 3, 11 => 0x301da6038020848c01a00000c0703a7d0080f1c406800003e9807038020840f01a00000c070082103c3f1bc0680000301c0e0082403c3301a00000c07038020840f75806800007038020840f0e8060020000000301c340082103c0670000301c0ec50020840f01a0000000301c0e008211140670000301c0e0082103fa501a00000fa401c0e0082103c0680000301c0e008210903b01a0005c407038020840f0e806800003038680082103c0600200000c07038020840f01ba38
  | 8, 3, 12 => 0xc07038020842403c060024004788101c0e0082103c0680000000c070380208451019c0000c07038021ec2103c0680000301c0e0082403c3a01a0000000301c0e0086c03c0670000000c070380201071019c0000c07038020840f7780680000301c0e874020840f01a00000d1e01c0e008210800680000301c0e1942103c2e01a0005700301c0e008210ec0680000301c0e0082103f0c01a00000c07038780840f0185880000301c0e0082103c2e01a0000a00301da6038020840f8
  | 8, 3, 13 => 0xc07038020840f17dc0001d58038400082103c068000035b007038020840f01a00000c5301c0e0840f0b80680000301c0e008241300f01a00000c078a40e0082103c0680000301ecc038020840f01a0000000301c02084041bc067002260a00301c0e0082103e00000c078340e0082103c0680000000c07039380840f161c000a00301c0e008780840f80000301c0e620100840f01a00000c070380228c2403c0680000301e7d0082103c6f01a00000c07038020840f740068
  | 8, 3, 14 => 0xc071a0100840f019c0000c07039380840f0b80680002800d1e01c0e0082103e00000c07038020840f3480680000000c075a4100840f019c0000c078b40e0082103c0680000301c0e008210ec0602e00000c07038214700f0b80680000301c0e0082103ccd01a00000c07038020840fe9c068000a000c07038020843b01a00000c07038020843b1bc0680020201c0e0082103c3a01a0000000301c0e0080f1c406700003038650082103c3301a00000c07038930082103c068
  | 8, 3, 15 => 0x301d690382103c2e01a00000c075cc0e0080f1c40680000301c0e4e002084e001a00000c076980e008210ec0680000301c0e0080f1c40616200035c0301c0e008210fc0680000356c070082103c6f01a00000c07038020849703c0680000301c0e0096f0840401a00000c53038020840f0cc0680000000c07038020846a019c0000c077380e0082103c0680000301c0e0082103f1901a00000fa801c0e0082103c0680000301c0e008212a86f01a0000000301c020840f1bc067
  | 8, 4, 0 => 0x301c0e0402103c3b01a00000c0703a7d0082108006800003d6007038020840f01a00000c070082103c6f5680680000301c0e0082103c06ea600000c07038650082403c0680000301c0e0082103d9f01a00000c070382103c2e018db80000301c0e0082103e4701a00000c070380228c0f0180b8000a500c07038100840f01a00000c07038680840f0b80680002800c07038100840f01a00000c07038021642103c06800003038020c82103c06002000000030382103c2e0cc067
  | 8, 4, 1 => 0x301c0e0082103c0604e0000000000c070402403c0660000301c0e0096803c6f01a00000c07038023042103c0680000347807264020840f01a00042007038020840f0e80680000301c0e0840f0102e01a00000c07038021e0210ec0680000301d730082103c6f01a00000c07038026282103c0680000301c0e0096f0840f01a00000c5001c0e0082103c0680000301c09038020840401a00000c07038021300f0180b80000301c020840f1bc0616200000c0e4e0020840f0cc068
  | 8, 4, 2 => 0x301c0e0840f0b80607600301c0e008780840f0180090000301c0e0082103f4a01a0009f00301c0e0082103c0680002800c07038020840f0fe00001c0e0082103c330e806800003038020840f0cc0636e00000c07038020850e0180080000314c07038020900f01a00000c07038020840f01b4c800003038680082103c3301a00000c070380218c210500680000301c0eea8020840f01a00000d69038020840f0cc068001a000c07038020840401a00000ebd01c0e0082103c068
  | 8, 4, 3 => 0x1a000c07038020840f01a00000c070380203c7101b498003ad00c07038020840f01a00000d1e01c0e008210ec0680000000c070380208420019c0000c0e0082103c040cc0680000301c0e5bc2b0840f01a00000c078580e0840f0b806800007038020840f0ea4201a00000fac01c0e0082103c0680000000c070382403c2e019c0000c0703988008210fc0680000301c09038020840f01a00000c0703802087ab03c0680000314c07038020840f00200000c07038d80840f018008
  | 8, 4, 4 => 0x301c0e008244b80f01a00000c0e0082103c330181d8000000a00301c0e00821011c0000c07038020846c03c0680000301c0e008210107101a00000c070382103c2ebd00680000323807038020840f01a00000c0e0082103f5c0cc0680017d23807038020840f01a00001c0e0082128c0f0e80680000344407038020840401a0005f80301c0e0082103c0680000301c0e4e0020900f01a0000a00301c0e9f4020840f80015c00c070380209c0f01a0000008101c0e0082103c067
  | 8, 4, 5 => 0x301d73038020842001a00000c07038320840f0b80680000301c0e008213700636e00071c0301c0e0082103c0680000301fae038020840f01a00000c5301c0e0081503c0680000301c0e0082403c0636e00000c079ec0e0082103c0680000301c0e008210800616200000d1e0240e0082103c0680000301c0e1a0020900f01a00000c07038029382103c0680000301c0e0082103c0680600000003038020900f0cc0670000301d69038020900f01a00001c0e008211300f0e8068
  | 8, 4, 6 => 0xa00301c0e0082103dc0000c0703802084dc0100680000000c07038020848c019c0000c07038020840f1c40680000000c07038020848b019c0000c07038020900f0100680000301c0e009b60840f01a0000000301d140840f1bc0670000301c0e0082103c2a01a00000d1101c0e0082103c0680000000c07038100843f019c0035c0301c0e0080f1c40680000301c0ed68020840401a00000c07038020840faf00680000301c0e0080f0807101a00000c0703802087af03c068
  | 8, 4, 7 => 0x3ec407038020840f01a00000c0703802087b003c0680000301c0ed68020840f01a00000c07038020900f0181d800003038020c82103c3301a00000c07038020840fc6c068000035600e16c020840f01a00000c075600e00821010068000d700c070082103c6f01a00000c070082103c201bc068001a000c07038020852b01a00001c0e00af00840f0e80680000301c0e0082103d1901a00001c0e0082103ec40e80680000301c0e0402103d3101a0000a00301c0e008210fc068
  | 8, 4, 8 => 0x2800c075cc0e0082103e00000e3901c0e0082103c0680000301c0e9f4020843b01a00000c0703802087b303c068000035f4070382103c2e01a00000c07038020843f2ac0680002800c07038020840f1620005280301c0e0082103c0680000301c0e0082103d9301a00000c0703802084dc03c0680000000c07038211303b019c000000301c0e0080f18006700007038650082103c3a01a0005700301c0e2342103c0680000301d69038021080f01a00000c07ec80e0082103c068
  | 8, 4, 9 => 0x280070380208420019c0000c07038020843f2c00680000000c070402103c060f9c000003601c0e0082103c1d70000301c0e6200203c7101a000680032e40e0082103c0680000301c0e0082103c6d01a00001c0e0082103c3abbc0680000301d58038020840f01a00000d1e01c0e0082903c0680003600c07038100840f01a0000d8030d40e0082103c0680000000c07264020840f019c0000c07038100841403c0680000301c0e0082103c06ed600000c0703bb40082103c068
  | 8, 4, 10 => 0x301c0e0840f0ba8201a00000c070382103c2e0183e80000301d880082103c6f01a00000c07038020c82403c0680000301c0e0082101006002000000070382103c2e0e80670000301d58039020840f01a0000000301c100842403c067000035f40e0082103c3301a00000c070082103c6f63c068000035c407038020840401a00000c07038020840f01bb780000301c0e6f42103c2e01a00014c07038020840f0e8068003b600c07038020840f01a00000c07038100840f0b8068
  | 8, 4, 11 => 0x301c0e008f60840f01a00000c07038100840f0dc0680000301c0e0082103c06ee600000c0e009bd0840f0cc06800003038020402103c3301a00000c07038210900f0b8068001a000c07038b80840f01a00035c0301c0e0082108006800007039380082103c3a01a0000000301c020e02103c067000005700301c100840f019c0000c070082103c6f7240680000301fb8038020840f01a000a6c0301c0e0082103c0680000000c07038020843b019c0000c0703b1c0082103c068
  | 8, 4, 12 => 0x301d38008590840f01a00000c07038020840f01b6f80000000c53038020840f001c000000301d730082101006700007038680082103c3a01a00001c09038021e02103c0680015c00c070382103c2e01a00000c0760c0e0082103c06800000038020840f0cc3a019c0001d69038020840f0e80680000301c0e0082103c060020000000301c0e008212ac0670000000c070381003c71019c0000c07038020840fee80680000000c0703802084aa019c0000d7101c0e0082103c068
  | 8, 4, 13 => 0x7038020840f0103a01a00000c0e008210900f0cc0680000000c0703802084b0019c000000301c100840f1bc0670000301c0e0080f0ec7101a00000c07038af0082103c0680000301d73038020843b01a00000d7d01c0e0082403c0680000301c0e0082103f8101a0000000301c0e008ba03c0670000301c0e008210ec0616200001c0e0082103c3a018db80000301d58038020840f0fa0000a00301c0e0080f1c406800003038020840f0cc060fa00000c07038020840f01bbb8
  | 8, 4, 14 => 0x38d807038020840f01a00000c07038026f42403c0680000000c07038025a00f019c0000c070082103c3b1bc0680000301c0e0840f0b86f01a00000c07038020402403c0680000301c0e0082103c060c20000a0d700c07038020840f80003600c07038640840f01a0000a00301c0e0082103c2080015c00c0e0082103c3301a00000c070382103c2e4a80680000301c0e0082103c0615e0000a00301c020840f1bc0680000301c0e134020840f01a00000c07038100849703c068
  | 8, 4, 15 => 0x301d64038020840f01a00000c07ef40e0082103c0680000301c02084aa03c6f01a00000c07038020900f0183e80000301c0e0416f0840f01a000e0c0301c0e0082103c0680003600c07038020843f01a00000007038020900f0e80670000301c0e360020840f01a00000c070382103c2e0180b80000301c0e008210503f01a00000e0201c0e0082103c06800007038020840f0e80607600000c0703802087bc03c068000a000c070382103c2e01a00000c070398800821080068
  | 8, 5, 0 => 0x302807038020842001a0005700301c0e0082403c0680000301c09038100840f01a00000c0e0082103c330180b80026b00c070380203c7101a0004200301c0e008210100680000703802084fe03c3a01a00028003038020840f0cc0680000301da60382103c2e01a00000c07038020840f18006800003038020840f1bc3301a0000000301c0e0082903c0670000301c0e008210fc2e01a00000c07ef80e0082103c0680000301c0e0082103c000fa0007a80301c020840f1bc068
  | 8, 5, 1 => 0x301c0e0082103c06f0200000c07038026f40f0180b80000000c07038020fc71019c000a00301c0e008210800680000301c0e0082103e3801a0006800301c0e0402103c0680000301c0e1e02103c2e01a0009340301c0e0082103c0680000301c0e008210103301a00000c0703802efc2103c06800007038020c82103c3a01a0000a00301c0e620020840f80000000c070381008420019c0000c07a900e0082103c0680000301c0e008240480f01a00000c07038020840f01b5b8
  | 8, 5, 2 => 0x3c300c07038020840f01a00000c070380203d311c4068000d700c07038020843b01a00000c0e009bd0840c03c0680000000c070380209c0f019c0000c0703802084040e80680000301c0e008210ffa701a0000d80301c340082103c0680010800c07038020840f01a00000d7101c0e0082103c6e80000301d58038020853701a00000c07f080e0082103c068000036980e0082103c3301a00000c07038020840fdd80680000301c0ef04020840f01a00000d1e01c0e008210c4068
  | 8, 5, 3 => 0x301c0e0082403c0602e00000d1e01c0e0840f0b806800003f1007038020840f01a0000000301c0e0087b08006700003038021e02103c3301a00000c070380203c715780680000301c0e0082103c3301a0000d80301c0e0086c03c068000a000c07038020900f01a0000000301c020843f1bc0670025800c07038020840f01a00000c07038020900f1bc0680000301c0e0082128c0401a00001c0e194020840f0181d80000301c0e008210fcd201a00000c07039df0080f1c4068
  | 8, 5, 4 => 0x301da6038020900f01a00000c07038020500f1c40680000301c0e0082128c0f01a00000c0703a540082103c0680000301c0e0082103fc501a00035c030240e0082103c0680000301c0e0082103c3a01a0000002800c07038100840f70000301c0e0402103c7101a0005f407038020840f0e80680000301c0e0082103c0002e00000c07038020840f9080680000301c020840f4c46f01a00000d7d038680082103c0680000344407038100840f01a00000c07038020844c010068
  | 8, 5, 5 => 0x301c0e620020843b01a000f180301c0e0082103c0680000301c0e0080f1c42e01a00000c0703802084fe0e806800007038026f42103c3a01a00000d1e038020840f0cc0680000301c0e008211300f01a00000f0101c0e0082103c06800007038020402103c3a01a0000a00301c0e0082103c3b80000372c07038020840401a00000c07038025bc210fc068001fa00c07038020840f01a00000c07038020870303c0680000301c0e008212e80f01a0000d80301c0e0080f1c4068
  | 8, 5, 6 => 0x301d58038100840f01a00000c0703865008210100680000000c0703802084d2019c0000c07038020840f01bc880000301c0e009680840f01a0000000301c0e2342103c0670000301c0e0082103f4d01a00001c0e0082103c3a0183e80000000c07038214702e019c0000c07038021e02403c0680003600c070082103c6f01a00000c07038020850e03c0680000301c0e0080f1c5de01a00000c07008210500f1bc0680000301c0e040213700f01a000f1c0301c0e0082103c068
  | 9, 0, 0 => 0x7038020840f0e806700c07038026f42103c06800c07038020402103c06800d7d01c0e0082103c06800c07038020c82103c0680000301c0e0082403c06700c07038020840f0181d800c07038020840f01006800c07038020840f018db800c07038680082103c06800003038020840f0cc06700c075a40e0082103c06800c07039380082103c0680000301c0e0840f0b806700c5301c0e0082103c06800c07038650082103c068
  | 9, 0, 1 => 0xc07038020840f08006800c075cc0e0082103c06800c07038020840f0185880000301c0e0082103c0670000301c0e0082101006700c0703a7d0082103c06800c07038020840f0fc06800d1e01c0e0082103c06800c07038021e02103c06800c076980e0082103c06800c07038020840f0180b82800301c0e0082103c06800c07038020840f1bc0685700301c0e0082103c06800c07038020842403c06800c07038020840f0183e8
  | 9, 0, 2 => 0x301c0e0082108006700c070240e0082103c06800c07038025bc2103c0680000301c020840f1bc0670000301c0e0080f1c406700c07038020840f0dc06800c07038020840f0b80680d80301c0e0082103c06800c07038020841403c06800c07038020840f4c40680000301c0e008210fc06700c07038020840f0ec0680a00301c0e0082103c0680000301c0e0402103c06700c07039880082103c06835c0301c0e0082103c068
  | 9, 0, 3 => 0xc07038020844c03c06800c0703802084a303c06800c07038020840f0e806800c07038020840f0cc0684200301c0e0082103c06800c07038020840f01800800d7101c0e0082103c0680000301c0e008210ec06700c075600e0082103c06800c0703802084dc03c0680002800c07038020840f700c07038020840f1c406800d1101c0e0082103c0686800301c0e0082103c068
  | 10, 0, 0 => 0x301c0e0082103c067
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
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
  | 0, 0 => 0x7ffff803ffffe01fc3ffffffffffff00000000001e000000000f07800001ec06600198001b0198000666dfffff80000003ffffffe00380fe1e1f81c3e03f879fcf1f800000000f07e00019ec000001ffffe000000000000
  | 0, 1 => 0x19b35666596c866cd41f9b7ff001fe001fcffc007e7ff19b35000000007efdc1e00000001ffffe001e3c6007b01e3c60079e0fc000000000066cd5ffffe00fffff87ff00000000000003ffffe000007e000000003c1f800767be
  | 0, 2 => 0x19b3500000003ffffe1e00380001fe001c0e0000787cf1e3c60079e0fc78f1801ec00000001e78001e3c6007b01e000000000f000000000000000000000001e000007b01e0007ffff8f0000000000380001e0001c0e0000787cf
  | 0, 3 => 0xe00007800070380001e000078000000003c1e00074000fffff80000000000000000000001ffffe001e000007b0000000000000000001c1e38000019800180000000064d003f0607c060c00fc007f347efdc01e783f1fbf707fb0
  | 0, 4 => 0x1e3c6000000f078f19d5efb800000000000ffffff80000000000000003ffffe01ec078000000003c1e000747be1f800660006f07e00019ff46600198001b019800060001e3c60079e0fc78f19d5ef866cd4000000019b3507800
  | 0, 5 => 0xe67ff99fff93f99fffe66487f01e1e07e3c1fc0786030000007f800003ffffe01fc3ff000000003cffc007e7be003f0607c060c00fc1c7f3c78f1801e783f183040562c003c00079e00c78f19c5ef8000000000000ffffffffff
  | 0, 6 => 0x18304006180c860c10158b3fffffffffffffffffff800000007ffff803ffffe00003ff001fe001fcffc007e000fffff800007fc00001fe03c00001e1f8000e03f8007c0003306665960866cd4079b780fe1fffffc30000000000
  | 0, 7 => 0xe64ca999a69379932be064bff001fe001fc00000000001e039800618f0780e7d3ef878c10000003c1e304757be003306064060800cc00793400001fffffff00000007fffffff800000f000000000007e00198001bc1f800767ff
  | 0, 8 => 0xe03c07878070f80f01e5f3c00c018180182003000164de64caffffffff9932be1ffc78f18000003f1e000757be1e3c60079e0fc000000000078f0001e003f1e3c0757befffffff8007f00000000003ffffe0000000ffc007e000
  | 0, 9 => 0x3c00079e00c00f01c5e3800cc199965820033001e4dfe000780007f3f8001f1ffc00f0001e0003003c07178ee1c398079e0ff870e62bef87e00198001bc198000666de67ffffffffff99fffe7ffc7f0019e001bc1fc000667d
  | 0, 10 => 0xfffff8079e0fc00000000006000180001b0180000466d19b04660006c066c101d9b400001ffffe00003c000780fffffffffffffffffe01fc078c10018603e1e304757be19b356064060866cd41f93478001ffffe3cffffff47fe
  | 0, 11 => 0xffc007ffffff0000000000000001fffff80fffff807fd0000060000600000000193466cd598001b019b3507e6d000007ffff803ff00001fc3ffffe0000000e03f879800ffc007f8007f380001e1f3f80fe1e1f81c30000000000
  | 0, 12 => 0x19800666596c066cd4199b47ffe01ff803f1fff807830ffc0000000003ff001f800380fe1e1f81c3e03f87980019b35667df6c87efdc1fff46600199965b0198000666dfffff8000000078f19d400387ffffffffc3e1fff8b841
  | 0, 13 => 0x3ff807ff80c00ffe0600078f19ffffe3f00000000001ffff87fff8fc7fffe1e0c078f1801e783f1e3c675000e1cfbff9e7f07873ee2a10400cc0000000000330018001e000600006f078001d1ffc00001fe00000ffc00007f0
  | 0, 14 => 0x19b040000000066c101c00380fe00000000e03f879800ffc00007ff80fff001f800380001fe001c0e0000787ff19b35000000c066cd41f8b380001e0001c0e0000787cfe1c39ff861f03870e62a10466001fe001b0198000666d
  | 0, 15 => 0x19800666596c866000199b400001fffffffffffffffff000000000000000001c1e3bffffe000003cfffffff8001fbf70079e0fc7efdddfefb800006000040e000078182183040079e0c878f1815ef380fe00000000e03f879800
  | 1, 0 => 0x1e3c0007800fc78001d1ef866001fe001fc19800067ffe03007860070b80c01e5f3c78f1801e783f003c0007801e000000000f000001c1e386600198001b0000000064de03f800000003fffffe600066cd5fffffb21fbf707ffd
  | 1, 1 => 0x6732e1e46e3819cca07977ff0000000000ffffffe000e03f87800070380fe1e7f3c66c1199861b219b040766d19b35666596c866cd41e00078000000003c1e3c6747be000000000000078001c1efbffffffe187ffe1c39ff84f
  | 1, 2 => 0x1c1e3878f19fe1863fe1c39f504ee03c07878070f80001e1f3c00001fe00000fffff80000ffc007f8007f3ff00001fc078c00018003e1e300757be19800000000006600018003ff001fe001fc0000000000
  | 1, 3 => 0x1fb35000000f07ecd5dfef800f01ffffe030000000000e03f8187e010f80fe1e66086632b9869bb1198ca8666d000007ffff8038000001f006600199861b019b040666de00007f800703ff001e1ffc00001ffffe00e03f8007c0
  | 1, 4 => 0x19b35666596c8000000193400001ffffe00000007f80fffffff8000703ffffffff3f800000000000e0000780001e3c60000000078f19d400000001fe00000ffc00007f0e03c07800070380f01e5f3ffffff99965b2fffffffe6d
  | 1, 5 => 0xffc007f800003ff001f9fc0660019800000198000666019b350000000066cd41e00380001e1f81c0e03f8787cfe64001980013399001e064866fff99fffb319bff87e6d198007ffffffc6600019ffc7f01fe1f81c31fc07867cf
  | 1, 6 => 0x1ffffe7fffefc7fffe1f9f466001fffffb0198000666d19b356000060066cd41f9347800001e783c1e3c6747be18304606186c860c10159b7ffffffff81ff0000000000fffffff8007f3ffffffe003803206068041e00c878182
  | 1, 7 => 0xe03f80781f8f380fe1e60c3870e7fe187c0ffffffffffe07ffffffff0f81ffe261040000001e78001e3c6007b01e3f6607de6fc00cc00793478f1801e783f1e000747be000000079e003ffffe01ec380fe001e0003e03f879f8e
  | 1, 8 => 0x3c00078000c78f01c5ef866cd5ffffe0019b35078001fbf7667df6fc66cd41f9b7ffffe00001ffe1c39ff84fffc3fff87fff3ff0fe3a1c478f1801e003f1e3c6757bee03307864070b80cc1e7f3c00ffe01ffe03ffc007e7ff
  | 1, 9 => 0x3c06078060c00f01c5f3c00001ffffffffffffff800000007ffff80066cd4019838001fe007fc0e0007f87cf000007ffff80078f18000006600199e79b01fbc6067fd18334606586c860cd0179b46601598065b0198050666d
  | 1, 10 => 0xffffffffff803ffffffffc000001999658019b350066de67ff8000000399fffe600078f1801e783f003c07178effc0000000003ff001f80039932a0000000e64caf8000198006000060066000199347efddfffffbf19b3507e6d
  | 1, 11 => 0x1e000000000f078f19d5ef87800001e783c1e3c6007b0003f00078000c00fc1c7e3bffffffffffff19b3507e6d19b35666596c800000000007f0fe1e1fe3c1fc3f8683019b35199a693466cd41e64b80fe1fffffc3e03f879fcf
  | 1, 12 => 0xe00007fffff0380001e1f3c66ffe01ffe0319bff878001980000000003ffffe1800000001800018000000707cfffffffffff80000001fffc066cd599965b21fb3507ffde1c3980000703fffffffffc66cd599965b20033001e4d
  | 1, 13 => 0xffffffffffffc66cd41e003ff001fe001fce00007800019b00666006c866c001d9b7ffffffe00000fffffffff0000007ffffffc00ffe07fff870e601e79c01e3c60afb1000006600060066000019b780f0001e0003e03c07978e
  | 1, 14 => 0x330607de60878fd807ff7ffffffffffffe0000787cfe000078000700000000000380fe00000000e03f879f8e19800660006c07e00019ff478f18000003c1e3c675000e07ff99fff90f81ffe26003ffffe7fffe7ffffffff9b2
  | 1, 15 => 0xe64fb999e7937993efe264866cd5fffffff19b3507ffffe03e7807e7f3f80f8321c466c10018603219b040762c1fc07f87e00f380fe019f000000000001fffffff8000f19b35666596cb9932be064bf8fe1e1f81fffe3f87dfff
  | 2, 0 => 0x19b356665900066cd41f980660000000030198000662cfe000780007f380001e1f3f80001e1f81c3e0000787cf003306064060800cc1c7f3f80fe1e1f81c3e0000787cff9b357e6597cbe6cd5fffbf870fffe1ffc0e1c3f8a841
  | 2, 1 => 0x1e3c0000000f078f01d5ef866cd5fffffb219b3507e6d1fb35666596f866cd41f9b400ffe01ffe03003ff81ffffffff8000000380001e00007efdd99f7dbf1fbf707ffdffffffffffffc78001d1efbfffffe1f81c3ffffffffcf
  | 2, 2 => 0xf98007e0007c3e6001f9fbc7f01f9e07fbc1fc078667dfe000000000f3f8001f1efb80fffe1fffc3e03fff9fcf00000007ff80fffffffffff80001e1f81c0e0000787cf19b357ffffecbffffe1fff7ff000000003cffc007e000
  | 2, 3 => 0xffc007f8007f000ffe0600380fe1fffffc3ffffff9fff1fc078781f8f380fe1e7f3c7fcdf9f97fbe1ff3787e7d1e3c60079e0ff870e62a10780fe1e1f81c3e03f8007c0003fffffffffc00ffe07ffc07f061fe060301fc1f378e
  | 2, 4 => 0x1e3c67f861f0078f19d4107ffffe01fffff000007f80fe1c39ff861f0078f19d5ef87ef1999e79bf198000666df870c99e389cbe1c32358b07800001e003c1e3c0747beffccf9f9bf9f7ff33ff86c80000000000000000000000
  | 2, 5 => 0xfffff800000f3fffffffef87800000000001e00074000e00000000000380001e1e3bff00001ffffc003fffe00f19b35006180c866cd41f8b07f0001e0003c1fc00060301fb35666596f87ecd5dfffc600000000030180000462c
  | 2, 6 => 0x19b35666596c866000199b478f1801e783f1e3c600000e03f8787e070c7f01e180c066cd40000000198000600001fff87fff80c07ffe0e00066cc199901b219b3007e6d000006665900066cd40198387f19ffe79c3e1fc60b041
  | 2, 7 => 0x1ffff807ff8fc7fffe1e0c3870e7fffffc3e1c398a841e00007fffff00000000000078f0001e003f003c07178e19b04666186c866000199b478f1801e783f1e000007b0fffff800000000000001fffffffffffffffe03f879fcf
  | 2, 8 => 0xffc001f8001f3ff001f86c800ffffe001fc003ff81fff003ffff80000fff00007fc00000199f7c001fbf7007f01fbf7000000007efddde00399001fe001fce6400787ffe03f80781ff0c7f01fe60fc60cc181901b21833005e6d
  | 2, 9 => 0xfffff800007ffffffe01fc000ffe01ffe03ffffffffffe00007878070380f01e1f3f870e7fe187c0e1c39ff84f000007ffe0003ffffe01fc3ffffe00001ffffffffffffe00007fffff03fffffe1ffc00001e000000e0000007c0
  | 2, 10 => 0x19bf5667d96cc66fd5dffbc00cc1fffffff0033001fff19b350079e0007efdc1fec000f0001e78031e3c6007b0e64cae665913466cd5e198800fff81fff83003ff81e4d1e3c6000000f078001d1efb80001e0001c0fe000787ff
  | 2, 11 => 0x1e000006180f078c11d1efb87001fe001c0e1c000a0411e3c60079e0fc78f19d1efbffffffe001fcffffffffff003fffffff80fffffe07fc00000001ffe00003ff80000000000079e003ffffe00003ffffffffffffffc007e7ff
  | 2, 12 => 0x1e3c4007980fc78f11d5ef800001ffffe0000000007f0fff357ffffff80000000003ffcc1ff901fefff307ffffe1c39ff861f0387ffe2e1047fcd59f965be1ff3507e7d003f0607c060c00cc0079347ff1e01e783f1ffc7f77be
  | 2, 13 => 0x1fbf7667df6fc7efdddfffc66cd59f97fbe19b3507e7d1fbf70079e0fc66cd41e003ff001fe001fcffffffe7ff19b35606406c800cc01f93780fe000001c3e03f879fcfffff87ffe07fffffe1ffffc78ffe01ffe3f1e3fff5fbe
  | 2, 14 => 0xe64ca9982093781023e000878f1801e783f1e3c6757ffffc007f8007f078001d1ef866ffe000000019bff87800fff357fe597fbffcd5ffffc66cd5ff965fe19b3507fff1e3c67ffff8fffffffd5ffb80fe1e1f81c0e03f879fcf
  | 2, 15 => 0x19b35667df6c866cd41f9b47f01e1e07e3cffffffffffffc007ffffff3ffffff9fffffffffffffff1e3c675000fffffff8007f3ff001f9ffc78018000783c1e006747bee64c8199a013799321e064bffffe000003f000007f80e
  | 3, 0 => 0xe03f8787e070f80fe007f37870e7fe187c0e1c398afffffffffffffffc00001fffff80fe1e1f81c3003c07178efffc60079e0fffff19fdefbff01ffe001fcffc07fe7ff19b35060190c066cd41e0807f01ffe1fffc1fc0786071
  | 3, 1 => 0x3f8007e000c00fe00600380fe1e1ff9c3fe3fe79ffff9f3dffe79fcbe7cf63f9b4060c598105800183102841e00007800070380fe1e1f3c78fd981f79bf1e3f675fff00330787e070c00cc007f3ff8ff9e1ff9fffe3fe7dfff
  | 3, 2 => 0xfffc600000003ffffffc00066fdd99f7db319bf707e6d1e3c60079e0fc78f1815ef3ffffe01e79ff1e3c67ffbf1e3c6000000fc00001d40387f01e1e07e3c1fc078600019b357e7f96c866cd41f9b7e7cf7fe187c0f9f3d8f841
  | 3, 3 => 0xfffff807ffffc00ffffe03c7ff1e1fe7e3f1ffc7f77be1e0060001e0f078018100c380fe1ffffe00ffffff9ff01e3c600000003fffffd400380fe1e1f81c3e03f879fc0fffffffffffffffffe00003ff01ffe001fcffc007e7ff
  | 3, 4 => 0x33000000003ffffe06003fff19ffe79fffffc67f7ff000007ffff80fffffe01fc066fff99fffb319b3507e6d1e3c67ffff8ffffffe01fc07fffe01ffe3f003ff87800fffffffffff0c0000000003ffffe01e783fffffffffbe
  | 3, 5 => 0xe03f80000070c00001e603f803200000000e00c878000fffffff8007ffff001fffffffffe0000000ffffffe0001e3fe007fe0fc78ff9d7ef87f01fffffe3c1fc0786030fffff8079e0fc78f19d5efb80cc1e0001c0e033079fcf
  | 3, 6 => 0xe03f8787e070ffffffffffc000000000000e03f879fcf06402818068301900a00040000019996400fffff80660ffffffffffffc00f01c5e3866cd59f97fb21ff3787e7de03f8787e000f80fe1e7f3bfffffe1f81ffe03f87ffcf
  | 3, 7 => 0x1fccf879bf8f47f33e180c000f0001e783f003c0717beffffffffffffc78f19d5ef878f19ffffe3f1e3c6757befffff800007f000001fe03f80fe1e0001c3e000079fcf198007f8006c3ff00019ff400001ffffe00ffc0000000
  | 3, 8 => 0x19b35666596cbfffffffffc00000000000019b3507e6d0033060640608000000193400001ffffe00ffff8007f0fffffffffffffff00001fc3800e1fe187c0e1c3988841e03f8607c060f80fe1e7f3c6600198001b019b3507e6d
  | 3, 9 => 0xe64ca981a01079932be060bff0e7fe187fcffc39fefff1e3c60079e0fc78f01d5ef800ffe0000003ffffffffff198007ffffec3ffffe19ff7fe001f8001fcff8007e7ff003c60079e00c00f180400380fffe1fffc3e03f879fcf
  | 3, 10 => 0x1e3c60079e0fc78001d0000000000000000003ff818001e3c00079e0fc78f19d5efb870e7fe187c0e003808841e00007f8007f380001e1ffc00001fff8000ffff8007f0e03f8787e070f80001e0003810226608240e040888000
  | 3, 11 => 0xe1ff9fffe1f0f87fe7eff3f800e1e0181c0e003808841e0330787e070b80fe1e7f3c66cd599fffb219bff87e6d1fbc66679e6fc7ef19ddffc78f1801e783f1e3c67578effc0f9f83f9f3ff03e380c000cd401964020033501800
  | 3, 12 => 0xe03fd787f970f80ff5e7f3c66cd5fffffb20000000000e64ca999a693799001e064866fff99965b219bff87e6de64ca998001339932be064b80fe001e0003e03f87980000000007ff80c00000000039932a000004d0000078002
  | 3, 13 => 0x1c01878018000700608003e6001fe001f0ffc007e7fffe3c67879e7fff8f19f5ffc78f1801e783f1e3c67ffbf000000079e00078f19c1efbffffe01ffe03fffffff800000007ffff803ffffe1fff400ffe0000000003ff81800
  | 3, 14 => 0x7fe59003ffffe01fc078f1801e783f183c4757aef9bfd00000003ffffffe003f8ff80000000ffffffd800fe3fe0079e0fff8ff9f7ef800fe001ffe03003ff81800e64ca800001379932be064800cc181f0182003f001fcd
  | 3, 15 => 0x19b35666596c87efdc1f9b400ffe01ffe031ffff878301e3c60079e00c78f19d5ef866cd599965b219bff87e6dffff87ffe07fc0000000003ffffe00001fffffffff80fe64000000000399001e000381fe3e7f83c3e07f8f9fcf
  | 4, 0 => 0xfffffffe597f8000000000000001ffffe00fffff80660ffffffffffffc78f1801ec000fe181f8183003f801e4d1ffc78079e0fc78f19ddef800001ffffffffffff807ffffffff87e070c000000000380fe1e0001c0e03f879800
  | 4, 1 => 0xe003878060703800e1e3f3c78ffe01ffe3f1e3c6757befffff80000003ffffe00003ffffe0000000000007f800e03f9f87e1f0f80fe7e7f3c78f1801ffe3f1e3c6757be000006064060000cc001934000000000000e64caf8192
  | 4, 2 => 0xe1c3980000700000002a007ff01ffe07ffcffc07fe7ff19b35667d96c866fd41ffb400cc1e1f81820033001e4dffff800000003ffffffe003fff19fe001fcfffc67f7ff000007ffff803f8ff801fc380fe000001c3e03f87980f
  | 4, 3 => 0xffc00780007f3ff001f9fffffffffffffffe03f8007c0ffff87ffe07ff80fe1e7f3c78f1801e783f1e3c67562c00330666596c800cc0079b478f1801e783f1e304757be000007ffff803ffffe01f03ff001fe001c0ffc007e7ff
  | 4, 4 => 0x7ffff803ffffe01ec3ff001fe001fcffffffffff1ff37e7e5fef866cd41f9b466000000000019b35060001e3ff8079e0fc78fffd7ef87fcdf99965be19b3507e6de1c007f861f03870e62810400ff801ff803003fe01800
  | 4, 5 => 0xffc007f8007f07e001d9ffc000000000000e1c398a841ffff87f8007f3fffe1ffffc66cd5981058019b3507841003306000060000cc00793400001ffffe00e03f800000fff357f8007f3ffcd5ffffc66cd5ff9e7f219b3507e6d
  | 4, 6 => 0xfffff80000003fff19fc00380fe1e1f81c3ffffff9fcf1fbf7667df6fc00000000007efddfffffbf00000000001ff37fffffffc7fcde1fffffffff99f7dbf0000000000003356065960800cd407937ffffe01e783ffffffff800
  | 4, 7 => 0xe03f8787e070f80fe1e1f3c78f1801e783c1e3c6757beffc007ffffff3ffffe01fc07fcdf99965b21ff3787e6d1ff378781f8f07fcde1e0c380fc1e1f01c3e03f079fcfe1c39ffffff03ffffe2bfc400001fe18600e1c3980040
  | 4, 8 => 0xffc00000007f000001f803c7800001e783f1e000747bee03f87ffe1f0f80fe1e7f3fff023fe083fcffc08fe7ff1fc05078190f07f014180c000001fe001fc00000007ff00000667df003ffffe01fc066cd400001b219b350780d
  | 4, 9 => 0xe03f87864070b80fe1e7f3fffffffffffffe03f879800fffff8078000ffffffffe3800001ffffe00fffff807f0e03307864070b80001e1f3c78f1801e783f1e3fff5fbeffc007f8007f066000199b478f1801e783f003c071000
  | 4, 10 => 0x1fc078781f8f07f000180c3ffffe00001ff000007e00f1e3ff8079e0fc78f19d7ef878001fe0003cffc00747fee03f8787e070f80fe1e7f3c66cd599f7dbf19b3507fffffc007f8007f3ff00019ff400000000000000000007ff
  | 4, 11 => 0x1e3c60079e0fffffffd5ef87f01e000003c0000006000fffffe60006c3fffffff9b466fff99965b319b3507e6dfffffff861ffc00001fe13f810226608240e64caf81921fc000781f8f07f01e180c3fffffe1f81c3fffffff800
  | 4, 12 => 0xe03f8787fff0f80fe1e7f3fffffffffffff0000000000e1c39ff861f03870e600100000000000000ffffff57fefffff80000003ffffe1e00000cc0000000019b3501800e64ca999a68039932be06407fffe1e07e3f1fc0787830
  | 4, 13 => 0x1ff37800000007fcde1e0007e001fe001bcffc00767fffffc07ff807fffff01fdffc00001fffffc3fffff807fffffffff861f03ffffffe107870e60000000e1c398a800e1c39ff861f038700028107ff001fe001fcfe0007c7ff
  | 4, 14 => 0x1e3c60079e0fc78f19d5efbffffe0000003fffffff800e03f8787e070f80fe1e7f3c7efdc000000019b3507800e03fff87e070f80fffe7f3fffffffffffffffc007e000000000000000380fe00000000001fffffc0fffff807f1
  | 4, 15 => 0x19b350065900866cd41e00066ffffffffff19bff87ffff9bfd7e7f97cfe6ff5fffbc00001ffffe00ffffffffff0000000000003ffffe01fc380fe1e1ff9c3e03f879fcfe0408ff861f038102220107ffffffffffff0000001800
  | 5, 0 => 0x1fc078001e0f07f01e180c000001fffffff1fc07867ffe1c317f841703870c42a10780fe1e1fffc3e03fff9fcffffc67ffffffc00000000006601418064301980506020183c40079e0cc78f19d5ef800ffe01e7803003ff81800
  | 5, 1 => 0x7ffff803ffffe19fc000001ffffe00fffff81ff0ffc00660006f3ff001f9ffc66cdf9997fb219b3787e6de03f8787e070f80fffe7f3c66cd5ff965b219b3507e6de03fff87e070f80fe1e7f3c7efdd99965b219b3507e6d
  | 5, 2 => 0xe03fe787fe70f80ff9e7f3f80f01e1f81c3e03f8797cf000007ffff803ffcd401fc07f01e1e0003c1fc078603019831660416c0660c41b9b780fe1fffffc3e03f879fff1e3c6007ff8fc78fffd5efb80321e1f81c3e00c8787cf
  | 5, 3 => 0x787fe003ffffe01fc0000001e07e3c0000000030000007ffff803ffffe2bfc400cc1819018219b3507e6dfffff8079e003fffffffec3ff001ffffffcffc007e7fffe0007f8007f3ff001f1ffc00fc1e1f8183e03f871fcf
  | 5, 4 => 0x3fffffffefb80001e0001c0e03f879fcffffff800007fc00001fffffff001fff81fcffff87e7ff000007ffff8007efdc01fc07f01e1e07e3c1fc07867ffffffffffffffc000000010400001ffffe00fffff807ff
  | 5, 5 => 0x666596c800000019b7870e7fe001c0e1c398a8411e3c60079e0fc7efdddfffc7f01e1e07e3c1ffff878301fc07800000f07f01e180c066cd400000001fbf707800000000781f803ffffe000c3ffc11ff861fefff047f7ff
  | 5, 6 => 0x1e3040079e0f878f19d5ef800001fffffff00000007cf19b357ffffec866cd41fff4000e600186000003980800ffc007f8007f3ff001f9ef87efdc0000000ffffff78001fc060781e0f07f018180c000001fffffff00000007ff
  | 5, 7 => 0xffc00660006c3ff001f99b466ff599fe5b319bfd07e6d1fc07fffff8f3ffffe19fc0000001e07e001fc0780030fffff8781fffc7f01ffe0ffffffe0000000ffffff9800003ffffffff0c00ffe061047ecdd9997dbe1fb3707e7d
  | 5, 8 => 0x19b357e7f97cc66cd41ffbffff180000000fffc67f000003ff8000000c0000006003ffffffffffff00000007ff000007ffffffc0000000003ffffe00001ff000007980f003300060000800cc00783078f1801e783f000007078e
  | 5, 9 => 0x1e0000079e0f078001d1efbffffe00000001fbf777800000007ffffff00000001fffff001fffffffffc007e7ffe03f87ffe070f80fe1e7f3fffffe000004dfffffff802e64c21998613799309e064b9932a6669a4de00c878182
  | 5, 10 => 0x1e3c60079e0fc7ff1fddefbfffff99965ff19b357fe6f19b35000006c8000001e03478f18018603e1e3c6757befffc67ff9e7ffff001f9fffffffffffffff003ff81800003ff807ff80c0000000000000006669a4d0000000192
  | 5, 11 => 0xfffff80000003ffcd5fe0007f01ffffffff00000067ff003306064060800cc006000000000000000ffc007e7ff19bf5667d96cc66cd41f9b7ffffe0000000fffffff800ffc007f8007f3ff001e1ffffffe1fffffff0000000000
  | 5, 12 => 0xfff3500000003ffffffe00380fe1e0001c0e0000787cf000078001f8000001e0000380fe1e1f81c3003f071fcfffffff87e070f80fe1e7f3c78f1801e783f1e3c6717beffc007f8007f3ff001f9fffffffe0000000f9bfd7f800
  | 5, 13 => 0x79e0fc0000001efbffffe0000000ffff87f80019b35666597fc66cd41f9bfffffe0000000fe3fe7d80019b35666596c866cd41f9b400ffffffffff0000001fff19b357ffffffc66cd41f9b47e01c1807c3c1f80706030
  | 5, 14 => 0xffffffffffffc00000180007f01e000003cfffffffffffffff8781f8f3ffffffe0c07f01e00000001fc07860001e304006180f878001d1ef866cd4000000000330018001e3f7007df0fc78fddd7ef878f19fffffff1e3c6757ff
  | 5, 15 => 0x7f8000000000000003ffffe0000000fffffff830000007ffff803fff1801fc3fffffffe79ff0000000000e03f8787e070f80fe1e7fffffffe000003cfffffff800ffc007f8007f3ff01ff9fff9932a6669a4de64caf8000
  | 6, 0 => 0xffffffffffff000000000039932a006180de64caf8192ffc007ff9e7f3fff19f9ffc00001ffe7800fffff807f0183c4007980cc60f11d5ebbfffffe1ff9ff0000000000e03f87fffff0fffffe01fc066cf7999e7b219b3d87e6d
  | 6, 1 => 0xffc007f8007f3ff001f9fc000001fffffb200000007fd00000000000007f01e180c3ffffffffffff198000666dffc007f8007f3ff001f99b7ff0fffe187fce1c398e841e1c39ff861f03ff0fe3a1c478f3a01efa3f1e3cef57be
  | 6, 2 => 0xe00c8199a69079932be064866cd598001b21980007e6df9bfd7fffffcc0000000003ff001e0001c0ffc007e7cf003c07ffff80ffffffc5ffb98328606984de60ca78192e1c39ff861f03870e62a000000000000000ffffffe7ff
  | 6, 3 => 0xffc007f8000f3ff001f9ff878f1801e783fffffffffff000000000000078f19d5efb80fe1fffffffe03f879fff00000787e070c0000001f3ffffffffffe00fffffff8001fc07fffffffc7f01e19ffc66cd599965b219b3507fff
  | 6, 4 => 0x19f35e7e59ec867cd61f9b79932bfffffff00000787ff003f7007df00c00fdc060007f01e1fffe3f1fc0786030e03f87878070f80fe1e7f3fffffe00001ff003ffff80f01b316664160806cc40f93400001fe187c00000000041
  | 6, 5 => 0x1e3c60079e0fc78f19d5ec387ffffe187c3e1c398b841fffff800007fc7f01ffe0fc000000000000000007f80f19b35666596c87fcde1f9f7ffffffff81ffffffffffffffc007f8007f3e6001f9fbffffe1fff81ffffc007e7ff
  | 6, 6 => 0xfffff800007fc00001d403b870e1fe181c0e1c380a841ffffffffff8fc000000000000001ffffe00f9bfd007e00000000000003ffffffffffffffe00001ff000007f800e03f87ffe070ffffe1e7ffc00ffe01ffe03003ff81800
  | 6, 7 => 0xffc007f8007f3ff001f9ffc78f1e01e7e3f1e3c7f57be000ca801a68040032a00003ff001ffffe00ffffffe7f0003307ffffe0800cc007937f8ff9e1ff9ffe03f879fcfe03f8787e070f80fe1e7e3bff001fe001fcffc007e7cf
  | 6, 8 => 0x19b35666596cbffffe1f9b7870e7fffffffe1c398afffffc01ff801ff3ff007f9ffc00001fe187c0ffffffffffffffffffffffc000002a00780001e1901c0e0330787cf1e3c60079e0fc78f19d5efbff001fe187fcffc007e7ff
  | 6, 9 => 0x3c0787e000f80fe1c5f3866cd4000000019b3507e6dffffffffffffc7f01e180c07f01e1e07e3c00000000000000000000003fffffe7fffffffffffffffe1c398a841e1c39ff861f00000000000380fe1e1f81c3e03c0797cf
  | 6, 10 => 0x7fc000000003f80fe1e1f81c3e033079fcfffccf80000003ff33ff800380fe1e1f81c3e03f879e4de03faf87e6f0f80febe7f3f990006669a4ce64caf8192000007fffff0c0000001ffc66cd599fffb319b3507e6d
  | 6, 11 => 0xf9bfd666596cbe6ff5ff9b400ffe01ffe03003f801800fe3fe7ffffffc0000000003ffffffffffff000007f80ffffff800007fc0000000003e6fe1f9f81f3f9bf87ffeffffff80000003fffffffffc000000000000fffffff800
  | 6, 12 => 0xfffffe67df6fffffffffffc78f1999f7c3f1fbf7757feffffe7fffe7ffffff9ffffc7efdd99965b21fbf777e6de03f86064060b80fe1e7937fffff99965b2000000000019b357fe596cbffcd41fff40000000000001e3c600000
  | 6, 13 => 0xe64ca999a69340000000003e0ff1e1fe1f3f83fc7dfeffff357fe597f80000000003fffffffffe0000000000001e3c60078000c78f19d5e3bfff19ffe79ff0000000000f9bfd787e070fe6ff5fff3ffff19ffffffffffffff7ff
  | 6, 14 => 0x7fe59003ffcd401fc018308006180d060c2701921e3c67ff9e0fffff19d5ffbffcd5ffffffefffffffffffffffffffffffffffe1fff7ffffffffffff1fbf777fff00000787fe003f8ff801fc000cc1fffff82fffff81ffd
  | 6, 15 => 0xffffffffffffffffffffffc000000000000ffc0000000ffbff7e7ff7fffeffdffffffffffffffffff9bfd7ffefe03f8787e070c00cc007937fffffffe79ffffffffffffffff77ffdf7fffffddffffffffe1e1f81c3ffff87ffcf
  | 7, 0 => 0xfff35666596cbffcd5ff9b7f8ff9fffffffffffffdfff00330787e060b80fe007f37fffffffffe3ffffffffffefffffe064060bfffffff937ffffffffffb2fffffffffdffffffffffffc00cc007937ffffffffffffffffffffcf
  | 7, 1 => 0xfffffffe597fbffffffffffffffff9fe5f3ffffffffeffffffffffffffffcd5ffffffffe00000000ffff87f800fffffe66596cbffffffe00380fe1e1f8000e03f879fc0f9bfd00000003e6ff5fe00078f19e1ff83ffe3fe757fe
  | 7, 2 => 0xfe3fe00000003f8ff9f6003e6ff5ffffff3ffffffffffffffffffffffffffffff9b7ffffffffffffffffff57fee03f87e7f970fe6ff5e7fbfffffe0186032fffffffe2cffffffffffffff8ff9f7ffc00001f9fe400f9bfd007e0
  | 7, 3 => 0xfe3fe787fe7fc78f19d5ef866cd5fffffb2fffff807f0ffffff87e0003ffffffff03fffffffffffffffc67f7ffffffffffffff3fffffffffc78f1801e78001e3c6757b0fffc67ff9e7fc78f19d5efbe6ff5f9fe5f30000000000
  | 7, 4 => 0x199a68039932a0064060c11ffffe32fffff857fcffffffffffffc60c10158b078f19ffffe00ffffff57f000000000000000000000003e6ff5f9fe5f319b3507e6dffff87fffffffffffffffffffcd5ff965feffc007e7ff
  | 7, 5 => 0xfffffe66596c866cd41f9b7ffffffffffffffff87fffffffffffffffffffffffffc07efddfffffbfffffff7fff003c00000000000f01c4003e6ff5f9fe5f3e03f879fcfe03f8000000000000000003ffffffffffffffffff9fff
  | 7, 6 => 0x3c00078000c0000000003fffffe1ff9fffffffffffffe3fe787fe7fc0000000003f8ff9e1f81c3fe3fe7dfcffff357fe597f866cd41f9b400001e1f8000fffff807c0ffffffffff803ffffe01fc00000001e0000003c000780
  | 7, 7 => 0x1fbf7667df6fc78f19d5ef800001ffe7800fffc6007f0ffffd7fff97ffffff5ffffc78f1801860321e3c67562cffc00000000000000000003ffffe000000019b35078001e3c6000000000000000003ff001ff965fcfff357e7ff
  | 7, 8 => 0xffffffffffffffffffffefbfffff9996400fffffffe60ffffffffffffc66cd401983ffffffffffffffffffe7fffffffffffff0fffffffffffffcd40000000fff357f80019b357e7f96cbe6ff41ffb400001e1f80000000000000
  | 7, 9 => 0x1e78000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x956affffff8a3ffffe81fc3ffffffffffff956afc053a5e1402aa8a3fd7850181ee8e644198821b2399101fe6dfffffd5575c03ffffffeb17aafe1e1f81d7eabf87ffcf7f9506ea8a7fdfe541ffffe55abfffffe28956af80530
  | 0, 1 => 0x39b35666596c8e6cd47f9b7ff541fea29ffffd507ffffbdfbfd5575c03ffffefeb1655abfffffe28df7efa07b05e3c62af9e3fc50a19014eaf7efffffff28fffffbfff5956afd5575803ffffe80b01fe541baa29ff7f9507ffff
  | 0, 2 => 0xbdfbfd5575c03ffffefeb17ff541fea29ffffd507ffff5e3c62af9e3fd78f1981ee850a18abe78285e3c6207b05e1402aa8a3fc50001014e850000aaa28285e140207b0df7effffffbfe55abf014ebaa541e0a01d7ea9507ffcf
  | 0, 3 => 0xea9507828075faa541fff3d78500aaa28ff5e140757befffffd5575c0255abf0000255abfffffe28df7efa07b05e1402aa8a3fd78501d5ef8e644198821b2399101fe6d6abf0687c075daafc1fff3dfefddbbf7dff7fbf77ffff
  | 0, 4 => 0x5e3c62af9e3fd78f19d5efbfffff555d700fffffffac5956affffff8a3ffffe81fc178500aaa28ff5e140757be7f9506ea8a7fdfe541ffffce644198821b2399101fe6d5e3c62af9e3fd78f19d5ef8e6cd5111450039b351fa45
  | 0, 5 => 0xc66ef99df793719bbf806485501e1e07e281540780030956affffff8a3ffffe81fc3ff541fea29ffffd507ffff6abf0687c075daafc1fff3d78f18abe78ff1c3865573e5e3c62af9e3fd78f19d5ef80000000000006a9503fac5
  | 0, 6 => 0x18304226182c860c10558b3ffffffffffffffffffffff956affffff8a3ffffe81fc3ff541fea29ffffd507ffff6a9500000075c000017e03e00aa1e1f8000eabf8207c039b35666596c8e6cd47f9b7ffffffffffff956afc053a
  | 0, 7 => 0xc64ca999a69371932b8064bff541fea29ff954004053a5e169aaaebbfd785a7d5ef978d10aba68ff5e344757be28b3060640648a2cc07f93400000aaa28ff000000053affffffffffffe55abf014e9fe541baa29ff7f9507ffff
  | 0, 8 => 0xeabd07878075faaf41fff3ca2c41818019228b101fe4dc64cabbbaebff1932b816e978500aaa28ff5e140757bedf7effffffbfe55abf014e978f00abe28ff5e3c0757beffffffffffffe55abf014ebfffff555d700fffffffac5
  | 0, 9 => 0x5e3c62af9e3fd78f19d5ef8e6cd599965b239b351fe6dfe9507aa8a7fffa541ffffd28f00a1e00d74a3c07578ea1c39ffaebffe870e62b5edfe541baa29ff3d9105ff7fc66efbbfffbff19bbf816e8f74419e829ba3dd101fe7d
  | 0, 10 => 0xffffffffffffe55abf014e8e244188821b2389101fe6d39b14666186c8e6c507f9b655abfffffe28df7efa07b0ffffffffffffffffff81fe978d10aba68ff5e344757be39b3564651648e6cd47f9377dfbfffffeffffffff57fe
  | 0, 11 => 0xffffffffffffe55abf014eaf7efffffffbafffffbfffd2891060200648a24407f934e6cd599965b239b351fe6d956affffff8a3ffffe81fc3fffff555d700fffffffac5ffd507fa8a7ffff541fffffaafe1e1f81d7802a84050a
  | 0, 12 => 0x39b35666596c8e6cd47f9b455aa01f5a828156a800030ffd5055000403ff541feb17aafe1e1f81d7eabf87ffcf3dbb76efdf6e9fefdcffff4e6cd599965b239b351fe6dfffffd5575c037dfbfd4a1287aff555d700a1ebf8a841
  | 0, 13 => 0x2af8057580000abe000037dfbfffffeff956afc053a156af87d7f8a055abe000c178f18abe78ff5e3c6757bea1cbbd5165c02872ee2a104a2cc1011010028b301fa457e9506aa8a7fdfa541ffffe55001fea2828ffd50207f0
  | 0, 14 => 0x39b1444410400e6c507e917fffff555d700fffffffac5ffd5055000403ff541feb17aa541eaa29ffea9507ffff39b35666596c8e6cd47f9b7fa541eaa29fffe9507ffffa1c39d5061c02870e62a106f7441fea29babdd101ff7d
  | 0, 15 => 0x39910662086c8e64407f9b400000aaa28ff6a9503ffff6a9506828075daa541fff3fffffffffffffffffffffff7fbf76efdf7fdfefddfffff081006020045c2040601821c3862af9e2e978f18d5ef3aafe14158100eabf87fac5
  | 1, 0 => 0x5e3c02af8a3fd78f01d5ef8e6441baa29ff399101ff7feab507868075faad41fff3d78f18abe78ff5e3c6607ba5e1402aa8a3fd78501d5ef8e644198821b2399101fe6dfffffd5575c03ffffffeb16f7efffffffbafffffbfffd
  | 1, 1 => 0x2cf32e1e46e68b3cca7f977fffff555d700fffffffac5eabf8787e075faafe1fff3ce6c5199861b239b141fe6d39b35666596c8e6cd47f9b578f18abe78ff5e3c6757be5e1402aa8a3fd78501d5efbaf5e754187d7a1c39df84f
  | 1, 2 => 0x4a1402828035d28501d5e3b2d5a754186d7a1c39d504eeabd07878075faaf41fff3e55abfffffe28fffffa07f0ffd507fa8a7ffff54181fe978d00aba28ff5e340757be3991044000400e64407e917ffffffffffff956afc053a
  | 1, 3 => 0x7fb756eedb7fdfedd5fffff7dfbfffffeff956afc053ac22e8185e011708ba180608e666b98cb3b23999a9fe6d956affffff8a3ffffe81fc0e6c5199861b239b141fe6dffd507fa8a7ffff541ffffe55abfffffe28fffffa07f0
  | 1, 4 => 0x39b35666596c8e6cd47f9b655abfffffe28956af9fd35ffffffd7f5f5fffffffff3faa5414000100ea9507fac55e3c60051400178f19d4a1255abfffffe28fffffa07f0eabd07878075faaf41fff3ffffffdddf7b2fffffffeed
  | 1, 5 => 0xffd507fa8a4a3ff541fffd4e64419882120399101fe65bdfbfd5575c02f7efe7e917aafe1e1f81d7eabf87ffcfc6440198821371910180648e6eff99df7b239bbf9fe6d399106ea8a7fce64407fdfc5501eb4a56d7154078050a
  | 1, 6 => 0x3dfbfe7f7fee8f7efe7f9f6f7efffffffbabdfbf9ff7d39b3564651648e6cd47f93578f18abe78ff5e3c6757be38b14626186c8e2c507f9b7ffffffffffff956afc053afffffffffffffffffffffff083206068045c20c860182
  | 1, 7 => 0xeabf852d6a4a3aafe1febd6870e75418700ebd79bfac5806af9157580201abe0000255abfffffe28df7efa07b07ebf66afde7fcf2ed97fdfd78f18abe78ff5e3c6757be956affffff8a3ffffe81fc3aafe1e1f81d7eabf87ffcf
  | 1, 8 => 0x5e3c02af8a3fd78f01d5efaf7efffffff28bdfbf9ff757fbf76efdf7fcf6edd7fdfdaa54000001d7208105f84fb5c3fd787fca2d70fe2a1c578f18abe78ff5e3c6757beeab70786c075faadc1fff3c00abe015d6006abffbfac5
  | 1, 9 => 0x6abd06878075daaf41fff3c00000aaa28ff6a9503ffff956affffff8a2f7efe01dc3aa55fe0a57d7ea957fffcf956affffff8a37dfbe81ec0f6e59bbe79ba7fbd63fffd38b34626586c8e2cd07f9b4e645598865b2399151fe6d
  | 1, 10 => 0xffffffffffca3ffffffffd4e6cd599965b239b351fe6dc66ef9157580319bbf8020178f18abe78ff5e3c6757befffffd5575c03ffffffeb171932a4449200c64cae00803991064200648e64407f937ffffffffffffbdfbfdff7f
  | 1, 11 => 0x5e1402aa8a3fd78501d5ef978f18abe78ff5e3c6607ba6abf0687c075daafc1fff3fffffffffffffbdfbfdff7f39b35666596c844894010a0550be1e1fe281542f8003039b354ccd3534e6cd47ed5fffffffffffffffffffffff
  | 1, 12 => 0xffffffffffffffffffffffce6eff115d70039bbf9fa45bdfbfd5575c03ffffefeb15aa541a0a01d76a9507ffcf6a9502aa8a4a0000017f4d4f6cd5bbb6dba7fb753fffd2081000000401aa540feb14e6cd599965b239b351fe6d
  | 1, 13 => 0xffffffffffffef7eff7fdffff541fea29ffffd507ffff39b10666086c8e6c407f9b7ffffffffff28fffffffff5000002aa8a3fc00000014e8d2a58abe79285e3c62afb139910662086c8e64407f9b7aaf41e1e01d7eabd07ffcf
  | 1, 14 => 0x3cbb66afde6e9fafd8ffff7ffffffffffffffffffffffea9507828075e000010142baafe1e1f81d7eabf87ffcf3d9106ea8a6e9fe540ffff578f18abe78ff5e3c6757be806af9157580201abe000035dbbe7f7fe6dd76efe01b2
  | 1, 15 => 0xc64eb999e7937193af80648e6cd5bbb6dff39b351ff7fb483e5287e4a2d20f82a1c4e6c5199861b239b141fe6d802a8787e0003aafe081f0255abf555d6d7fffffa02ca39b35666596c94c994812a3fafe1ebfa9fffebf87ffff
  | 2, 0 => 0x39b3566659480e6cd47f994e644198821b2399101fe6dfe9507aa8a7fffa541fffffaa541e0a01d7ea9507ffcf6ab70686c075daadc1fff3faafe1e1f81d7eabf87ffcffbb757e6d97dfeedd5fffbe870ff541d700a1c3f8a841
  | 2, 1 => 0x5e3c02af8a3fd78f01d5efaf7efffffffbabdfbf9ff7d7fb756eedb7fcf6cd57fdfc00abe015d600002af80000fffffd5575c03ffffffeb15fefddbbf7dff7fbf77fffffffffffffffff7dfbfd5efbffffff5fd7d7ffffffffcf
  | 2, 2 => 0xfb9507e2887dfee541fffbcf745f9e87fba3dd179fe7dfe9507aa8a7fffa541fffffaafffe1fd7d7eabfffffcf0000000000001aa540feb17aafe1e1f81d7eabf87ffcfbdfbffffffeebffffeffff7ff541fea29ffffd507ffff
  | 2, 3 => 0xffd507fa8a7fe55001014ebffffffffffffffffffffff154078781f8a1ff55efebd4f7cdf9f97fba3df379fe7d5e3c62af9e3fcd2a592b5efaafe1e1f81d7eabf8607ca002afaafffbfc00abe014e92df06b5e06d74b7c1f578e
  | 2, 4 => 0x5e3c60051400178f19d4a11aa54000001d7000005f80fa1c39d5061c032d5a6d4a11fef59bbe79ff3db965ff7f9870cb3638aca61c32558b178f00abe28ff5e3c0757bed74cf9f9bf9b75d33f806c8a24410000100289101fa45
  | 2, 5 => 0xffffffffffffffffffffffd7850000000005e14075284ea9507828075faa541fff3daaffe015d7d7002afdf80f39b35666596c8e6cd47f9b4550001e0282815400000307fb756eedb7fdfedd5ffffc6040088820b2181001562c
  | 2, 6 => 0x39b35666596c8e6cd47f9b578f18abe78ff5e3c6607baeabf8787e075e00aa101428e6cd5111450039b351fa45016af8557580005abe00000e6cc199921b239b301fe6d1122566659080e6cd40198287a595545100a1e960a841
  | 2, 7 => 0x2af8057580000abe00002870e75418700a1c398a841ffffffffffffe55abf014e978f00abe28ff5e3c0757be39b14666186c8e6c507f9b578f18abe78ff5e3c6607bafffffd5575c0255abf00003ffffffffffffffffffffff
  | 2, 8 => 0xd74401f88a1b75d101806c800abeabffeff002af8053a954007fa8a0a3ff54081fc054a9dbbf7c287fbf7207f07fbf744555401fefddfeb1719100eea28ffc6440605ba7fd578781fffc5501f7e0fce2cc189921b238b301fe6d
  | 2, 9 => 0x6a9500000075daa54180b2800abe015d6006abffbfac5eabd07878075faaf41fff3e870e75418700a1c399f845956affffff8a3ffffe81fc1aa54000001d76a9507facfffffffffffffffffffffffe00001e0a0000ea950207c0
  | 2, 10 => 0x7bbf56e7d97ddeefd5fffbca2cc1abb29ff28b301ff7f3dbb76efdf4a1fefdcfffd578f18abe78ff5e3c6607ba5326566659194e6cd501988a2eff81dd79228bbf9fe4d5e3c62af9e3fd78f19d5efbfa541eaa29fffe9507ffff
  | 2, 11 => 0x5e3442ae9a3fd78d11d5efa870415400100a1c100a8415e3c62af9e3fd78f19d5efbffffffffffffffffffffff956affffff8a3ffffe81fc000abe015d600002af80000956affffff8a3ffffe81fc3ffffffffffffffffffffff
  | 2, 12 => 0x5e3c42af9a3fd78f11d5ef800000aaa28280000000530ffffffffffffe55abf014ebffdc1ffb29fffff707ffffa1c39d5061c02870e62a104f7cd59f96dba3df351fe7d6abf0687c075ca2ec17fd3d7df1ebfe7eff5f7c7f57be
  | 2, 13 => 0x7fbf76efdf7fdfefddffffce6cd59b96dba39b351fe7d7fbf76efdf7fcf6edd7fdffffffffffffffffffffffff28b3060640648a2cc07f935aa54000001d76a9507facfffff87ffea7fffffe1ffffd78fbeabffeff5e3eff57be
  | 2, 14 => 0xc244891020916010230000978f18abe78ff5e3c6757beffd507fa8a7ff7d501d5ef8e6eff115d70039bbf9fa45fff757fedb7ffffdd5ffffce6cd5bbb6dff39b351ff7fdf7effffffbfffffffd5ffbaafe1e1f81d7eabf87ffcf
  | 2, 15 => 0x3dbb76efdf6e8f6edc7fdf45501e1e07e287fd57bfaf5fffffffffffffffffffffffffffffffffffdf7eff57beffffffffffffffffffffffd78518aaa78ff5e146757bec64c8199a21371932180649aa54000001d7000005f80f
  | 3, 0 => 0xeabf8787e075faafe1fff3e870e75418700a1c398a8416a9502aa8a7fc000017f4ffaafe1e1f81d7ca3e87578efffd67ff9e7fffff59fffffff55ffea7fffffd57fffff39b3546459480e6cd47e9945501e1e07e281540780030
  | 3, 1 => 0x2a80056000000aa000003faff9ebff9fffebfe7ffffb9f3df7679ecae7cf67f9b4860c51010500218310a841eabf8787e075faafe1fff3dfafd9abf79ff7ebf67ffff28b30686c075ca2cc07fd3ffaff9ebff9fffebfe7ffff
  | 3, 2 => 0xfffffd5575c03ffffffeb14e6edd99d75b239bb71fe6d5e3c62af9e3fd78f19d5ef9faf58abe79ff5e3c67ffbf4a1400000035c00001540385501e1e07e281540780030b9bbd7e7f96cae6ef47fdb6e7cf7551c700b9f3d9fa45
  | 3, 3 => 0x6abff80575f5c00abf7e03d7df1ebfe7eff5f7c7f57be140060281e0a050018000c3ffffffffff28fffffffff5df7efd5575803fffffd4b13aafe1e1f81d7eabf87ffcfffffffffffffffffff81febff541fea29ffffd507ffff
  | 3, 4 => 0xbdfbfd5575c03ffffefeb17fff59ffe79fffffd67ffff956affffff8a3ffffe81fc0e6eff99df7b239bbf9fe6ddf7effffffbfffffff81fe800abe015d600002af80000ffffffffffffe55abf014ebffffffffffffffffffffff
  | 3, 5 => 0x6a9500000075c000017e03f083204048000c20c860080ffd507fa8a7ffff541ffffffffff555d700fffffffac55e3ee2affe3fd78fb9d5efa55abfffffe28956af80530fffffffffffff7dfbfd5efbaadc1e1b01d7eab707ffcf
  | 3, 6 => 0xeabf8787e075faafe1fff3c0000000000006a9503fac504402818068201100a0004255abfdddf620fffffa06e0fffffffffffff7dfbfd5ef8f7cdf9f97fba3df379fe7deabf8787e075faafe1fff3faafe1e1f81d7eabf87ffcf
  | 3, 7 => 0x1548f8793f8a05523e000c128f00abe28ff4a3c0757befffffffffffff7dfbfd5efb7dfbfffffeffdf7eff57be6a9500000075c000017e03faa541e0a01d7ea9507ffcfbdd107fa8a6ebff540ffff655abfffffe28fffffa07f0
  | 3, 8 => 0x39b35666596c9eedd4ffbb4000000000000289101fa4528b3060640648a2cc07f93655abfffffe28fffffa07f0ffffffffffffffffff81fea870e75418700a1c398a841eabf8787e075faafe1fff3ce644198821b2399101fe6d
  | 3, 9 => 0xc64ca991a49171932b8060bff5e7febafffffd79fffff5e3c62af9e3fd78f19d5ef80000000000006a9503fac5bdfbffffffeebffffeffff7fe541faa29ffff9507ffff002860051400000a1800003aafffe1fd7d7eabfffffcf
  | 3, 10 => 0x5e3c62af9e3fd78f19d5ef800000000000000000000005e3c62af9e3fd78f19d5efa870e75418700a1c398a841ea9507aa8a7ffaa541ffffe55aa1fffa828ffff8207f0eabf8787e075faafe1fff3e0102244082008040880000
  | 3, 11 => 0xebff9fd7e1f5faffe7fff3e820e14018100a08380a841eabf8787e075faafe1fff3ce6eff99df7b239bbf9fe6d7fbd66ef9e7fdfef59ffffd78f18abe78ff5e3c6757be9540f9783f8a25503e000c00089401144000022500000
  | 3, 12 => 0xeabfd787f175faaff5fff3ef7efffffffba956af80538c64ca999a69371932b80648e6eff99df7b239bbf9fe6dc64ca999a69371932b8064baafe1e1f81d7eabf87ffcf000000000000000000000010810000000450000040002
  | 3, 13 => 0x1401850018000500600003ff541fea29ffffd507fffffebd67af9e7fffaf59ffffd78f18abe78ff5e3c67ffbf5e3c62af9e3fd78f19d5efbfffff555d700fffffffac5956affffff8a3ffffefffd400abe015d600002af80000
  | 3, 14 => 0x956affffff8a3ffffe81fc178f18abe78ff5e3c6757befffffd5575c03ffffffeb17fffff555d700fffffffac5febfe7affe7fffaff9ffffc00abe015d600002af8000042040000001150810180208a2ec1a1f01926abf03ffcd
  | 3, 15 => 0x3dbb76675d6c9fefdcffbb400abe015d600002af800005e3c62af9e3fd78f19d5ef8e6cd599965b239b351fe6dffff87ffea7fe55aa1014ebfffff555d7d7fffffffacfc6440110000031910180203abfe3e5f83d7eaff8fffcf
  | 4, 0 => 0xffffffffffffe55abf014ea55abfffffe28fffffa07f0fffffffffffff7dfbf81ee8a2ee181d819228bb81fe4d5e3c62af9e3fd78f19d5efa55abfffffefffffffa07faffffffd7f5f5e55abf0142baafe1e1f81d7eabf87ffcf
  | 4, 1 => 0xea978782e075faa5e1fff3d78fbeabffeff5e3eff57befffffd5575c03fffff80b01aa5400000100000005f805eabf9f87e1f5faafe7fff3d78f18abe78ff5e3c6757be28b3060640648a2cc07f9340000000000004204020080
  | 4, 2 => 0x2081000000400000002a007ff55ffea7fffffd57fffff39bb56e7d96c9eefd4fffb6a2ee1e1f8192a8bb81ff4dfffffd5575c03ffffffeb17fff59ffe79fffffd67ffff956affffff8a3ffffe81fc3aafe141581d7eabf87facf
  | 4, 3 => 0xffd507fa8a7ffff541ffffffffffffffffffffffe07faffff87ffea7fffffe1ffffd78f18abe78ff5e3c6757be28b30626486c8a2cc07f9b578f18abe78ff5e3c6757be956affffff8a3ffffe81fc3ff541fea29ffffd507ffff
  | 4, 4 => 0x956affffff8a3ffffe81fc3ff541fea29ffffd507ffff3df37e7e5fee8f7cde7f9f4e6cd5111450039b351fa455e3efaafffbfd78fbfd5ef8e6cd599965b239b351fe6da1c39d5061c02870e62a10400ab8015d000002ae00000
  | 4, 5 => 0xffd507fa8a7ffff541ffffc000000000000208100a841ffff87ffea7fffffe1ffffce6cd5111450039b351fa4528b3060640648a2cc07f93655abfffffe28fffffa07f0fff757fedb7ffffdd5ffffce6cd599965b239b351fe6d
  | 4, 6 => 0xfffffd5575c03ffffffeb17ffffff5fd7d7ffffffffcf7fbf76efdf7fc54a9d014ebffffffffffff956afc053a3df37efedfffcf7cde7fdffffffffffffff956afc053a28b3560651648a2cd47f937ffffffffffffffffffffff
  | 4, 7 => 0xeabf8787e075faafe1fff3d78f18abe78ff5e3c6757beffffffffffffffffff81fe8f7cdf9d977b23df379fe6d3df37c7c5fca0f7cde7e9d7aafc1e1f01d7eabf07ffcfb5ebffffffca3ffffeabfc6050a75418600a1c3980040
  | 4, 8 => 0x6a9500000075c000017e03d78500aaa28ff5e140757beeabf8787e075faafe1fff3fff563feaabffffd58fffff154050781b0a055014000c000000aaa28ff000000053a956affffff8a3ffffe81fc0e6cd5111459239b351fa4d
  | 4, 9 => 0xeabf8787e075faafe1fff3fffffffffffffffffffffffffffffd7f5f5fffffffff3e55abfffffe28fffffa07f0eab70786c075faadc1fff3d78f18abe78ff5e3c6757beffd507fa8a7fef74417fdfd78f18abe78ff5e3c6757be
  | 4, 10 => 0x154078781f8a05501e000c1aa54000001d7000005f80f5e3c62af9e3fd78f19d5efb7d501fea28ffffd50757feffffffd7f5f5fffffffff3ce6cd5bbb6dff39b351ff7fffd507fa8a7ffff541ffffc0000000000000000000000
  | 4, 11 => 0xdf7effffffbfffffffd5ff80000000000000000000000ffffff777decbfffffffbb4e6cd599965b239b351fe6d6a9500000075c000017e03e010224408200c2448a0080154078781f8a05501e000c3ffffff5fd7d7ffffffffcf
  | 4, 12 => 0xeabf8787e075faafe1fff3fffffffffffff956afc053aa1c39d5061c02870e6001000000000000006a950352c4fffffd5575c03ffffffeb14e6cd5111450039b351fa45c64ca999a68231932b806405501e1e07e281540780030
  | 4, 13 => 0x3df37c5455c00f7cde7e917ff541fea29ffffd507fffffffd07ff8a7fffff41ffffe55abfffffefffffffa07fafffffd5575c03ffffffeb16870e75418700a1c398a841a1c39d5061c02870e62a107ff541fea29ffffd507ffff
  | 4, 14 => 0x5e3c62af9e3fd78f19d5efbfffff555d700fffffffac5eabf8787e075faafe1fff3dfefdd11555003dbb75fa45eabfff87f5f5faaffffff3fffffffffffffffffffffff802a850560003aafe080b0255abfffffe28fffffa07f0
  | 4, 15 => 0x39b3544451400e6cd47e914e6effbbfffff39bbf9ff7ffbbfd7e7f97dfeeff5fffbe55abfffffe28fffffbfff50000000000001aa54080b03faff9ebff9fffebfe7ffff80408910208020102200003ffffffffffff956afc053a
  | 5, 0 => 0x154078781f8a05501e000c000000aaa28ff000000053aa1c3155041402870c42a107aafffe1fd7d7eabfffffcfffffffffffffe55abf014e844014180642011005000205e3c62af9e3fd78f19d5ef800abe015d600002af80000
  | 5, 1 => 0x956affffff8a3ffffe81fc255abfffffe28fffffa07f0ffd507fa8a7ffff541ffffce6cdf99977b239b379fe6deabf8787e075faafe1fff3ef7cd5ffb6dbabdf351ff7deabf8787e075faafe1fff3dfefdd99d75b23dbb75fe6d
  | 5, 2 => 0xeabfe787f475faaff9fff3faafe1e1f81d7eabf87ffcf956affffff8a3ffffe81fc05501e1e07e28154078003039931662496c8e64c47f9b7aafe1ebfa9ffeabf87ffff5e3efaafffbfd78fbfd5efb08320e0e80d7c20c86058a
  | 5, 3 => 0x956affffff8a3ffffe81fc0000000a028280000000030956affffff8a3ffffeabfc4a2cc1819019228b301fe4dffffffffffca3ffffffffd7ffffffffffffffffffffffffd507fa8a7ffff541fffffaafe1e1f81d7eabf87ffcf
  | 5, 4 => 0x1aa540feb17aa541e0a01d7ea9507ffcf6a9500000075c000017e03ffffe1fffa9ffffff87ffff956affffff8a3ffffe81fc05501e1e07e281540780030ffffffffffffe55abf014ea55abfffffe28fffffa07f0
  | 5, 5 => 0x222082c800000010a2870e75418700a1c398a8415e3c62af9e3fdfaf59ffffc5501e1e07e28154078003000000000000000000000000f6edd11555007fbf73fac5956afd7d7f8a3ffffe80bc3ffd51ffa69fffff547ffff
  | 5, 6 => 0x5e3c62af9e3fd78f19d5ef800000aaa28ff000000053a39b356eedb6e8e6cd47fdf4000a600186000002980000ffd507fa8a7ffff541ffffffffff555d700fffffffac5154060781e0a055018000c000000aaa28ff000000053a
  | 5, 7 => 0xffd50772086cbff541ffbb4e6ef599de5b239bbd1fe6d956affffff8a3ffffe81fc05501e1e07e2815407800307fd578781fffc5501f7e0fffffff555d700fffffffac5002af8057580000abe00000f6cdd9b97dba3db371fe7d
  | 5, 8 => 0x39b356e6d97dce6cd47fdbffff595545100fffd67fac500000000000000000000003ffffffffffff956afc053a000002aa8a3fc00000014e9aa54000001d7000005f80f28b3060640648a2cc07f93578f18abe78ff5e3c6757be
  | 5, 9 => 0x5e3c62af9e3fd78f19d5efbfffff555d700fffffffac5000002aa8a3fc00000014ebff541fea29ffffd507ffffffff87ffea7fffffe1ffffffffff555d745fffffffac7c64c219986137193098064b1932a6669a4dc64cae0192
  | 5, 10 => 0x5e3c62af9e3fd78f19d5ef9eedd599965f739b355fe6f2891000000648000007e03578f18abe78ff5e3c6757befffd67ff9e7fffff59fffffffffffffffff956afc053a002af8057580000abe0000000000222084d0000000112
  | 5, 11 => 0xfffffd5575c03ffffffeb1400000aaa28ff000000053a28b3060640648a2cc07f9340000000000006a9503fac57bbf56e7d97dce6ed57fdbffffff555d700fffffffac5ffd507fa8a7ffff541fffffffffffffffff956afc053a
  | 5, 12 => 0xfffffd5575c03ffffffeb17aafe1e1f81d7eabf87ffcf00007800158000001e00003aafe1e1f81d7eabf87ffcfffffffd7f5f5fffffffff3d78f18abe78ff5e3c6757beffd507fa8a7ffff541ffffffffff555d700fffffffac5
  | 5, 13 => 0x2aa8a3fc00000014ebfffff555d700fffffffac539b35666597dce6cd47f9bffffff555d700fffffffac5bdfbff777decaf7efe7f9b400000aaa28ff000000053a39b356eedb7fce6cd47fdfc5401c1a07c281500700030
  | 5, 14 => 0xffffffffffffe55abf014e80000000000006a9503fac5fffffd7d7fca3ffffffebd45501e140560015407800005e3442ae9a3fd78d11d5ef8e6cd5111450039b351fa455e3e72afdf3fd78f9dd5ef978f18abe78ff5e3c6757be
  | 5, 15 => 0x954007fa8a0a255000014c3fffff555d700fffffffac5956affffff8a3ffffe81fc3ffffffffffff956afc053aeabf8787e075faafe1fff3ffffff555d700fffffffac5ffd507fa8a7ffff541fffff1932a6669a4dc64cae0192
  | 6, 0 => 0xffffffffffffe55abf014eb1932a6669a4dc64cae0192fffd67ff9e7fffff59ffffe55abfffffe28fffffa07f05a3c42a7983dd68f11d5ebbffffffffffff956afc053affffffffffffffffff81fe8e6cf7999e7b239b3d9fe6d
  | 6, 1 => 0xffd507fa8a7ffff541ffffc00000aaa28ba000000053800000000000000000000003ffffffffffffbdfbfdff7fffd507fa8a7ffff541ffffe870e75418700a1c398a841a1c39d5061c02870e62a10578f3aabefaff5e3cef57be
  | 6, 2 => 0xc64ca999a69371932b80648e644198821b2399101fe6dffffffffffffe55abf014ebff541f4a01d7ffd507ffcfdf7effffffbfffffffd5ffb18328626984dc60ca60192a1c39d5061c02870e62a1040000000000006a9503fac5
  | 6, 3 => 0xffd507fa8a7ffff541ffffd78f18abe78ff7ebd67ffff000000000000128500d4a13aafe1ebfa9ffeabf87ffff000002828035c000000142bffffffffff28fffffffff515407afa9fbfc5501e014e8e6cd599965b239b351fe6d
  | 6, 4 => 0x39f35e7659ec8e7cd67f9b508100aaa28ff000004053a002a70055500000a9c000005501e1e07e281540780030eabf8787e075faafe1fff3daa54000001d7000005f80f29b3164641648a6cc47f9340000000000000000000000
  | 6, 5 => 0x5e3c62af9e3fd78f19d5efa870e75418700a1c398a8416a9500000075c000017e03c000000000000000001f80539b35666596c8e6cd47f9b7ffffffffffffffffffffffffd507fa8a7ffff541ffffffffe1fffa9ffffff87ffff
  | 6, 6 => 0x6a9500000075c000015403a870e15418100a1c380a841ffffffffffffe55abf014ea55abfffffe28fffffa07f00000000000001aa540feb15aa54000001d7000005f80fffff87ffea7fffffe1ffffc00abe015d600002af80000
  | 6, 7 => 0xffffffffffffffffffffffd78f1eabe7eff5e3c7f57be0008a801248000022a00003ffffffffff28fffffffff5bdfbffffffeeaf7efe7fdf7faff9ebff9fffebfe7ffffeabf8787e075faafe1fff3fff541fea29ffffd507ffff
  | 6, 8 => 0xbdfbff777decbffffeffbb6870e7febafffa1c398ad7bffd51ffa8bfffff547ffffc0000000000006a9503fac5ffffffffffffe55abf2b4efaadc1e1b01d7eab707ffcfdf7effffffbff7dfbfd5efbff541fea29ffffd507ffff
  | 6, 9 => 0xca3e8787e035faafe1d5f38e6cd5111450039b351fa45ffffffffffffe55abf014e85501e1e07e2815407800300000000000001aa540feb17ffffffffffffb5ebfcad7ba1c39d5061c02050a600003aafe1e1f81d7eabf87ffcf
  | 6, 10 => 0x35c000000002baafe1e1f81d7eabf87ffcfd74cf951358035d33f80203aafe1e1f81d7eabf87ffcfeabfaf87e4f5faafebfff3f1932a6669a4dc64cae0192000002aa8a3fc00000014e8e6cd599965b239b351fe6d
  | 6, 11 => 0xfbbfd767796cbeeff5ffbb400abe015d600002af80000ffffffffffffe55abf014ebffffffffffff956afdfd3f6a9500000075c000010002beefe1f9fa1f7fbbf87ffeffffffd5575c03ffffffeb140000000000006a9503fac5
  | 6, 12 => 0xffffffffffffffffffffffd7cf9dbbf7cff7fbf7757feffffe7fffe7ffffff9ffffdfefdd99d75b27fbf77feedeabf87076064baafe1ffb37fffffdddf7b2956afc0428bdf357fedb6ebffdd4ffff450a1801450005e3c620280
  | 6, 13 => 0xc64ca999a69361122b0044beaff1e9fe1f7fabfc7ffeffff757fedb7fe55895014ebffffffffff28956afc05305e3c62879435d78f19d5e3bfff59ffe79ff956864053afbbfd7c7f175feeff5fff3fffffffffffffffffffffff
  | 6, 14 => 0x956257fedb0a3ffdd481fc118308226184d460c260192df7c67ff9e3fffff59d5ffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff942ae7affe0a3faff881fc2f7efffffffbafffffbfffd
  | 6, 15 => 0xffffffffffffffffffffffe550015400000ffd50202c0ffbff7efff7fffeffdfffffffffffffffffffffffffffeabf8787e075ea2ee17fd3fffffffffffffffffffffffffff77ffdf7fffffddffffffffe1f5f81d7ffff87ffcf
  | 7, 0 => 0xfff75776596cbffdd5ffbb7ffffffffffffffffffffffa8bb8787e064baafe0fff37ffffffffffffffffffffffffffff5775e4bfffffffb37ffffffffffbafffffffffdffffffffffffef7eff7fdffffffffffffffffffffffff
  | 7, 1 => 0xfffffffffffffffffffffffffffffdff7f7ffffffffefffffffffffffffffffffffffffe15558100ffff87fac5ffffff777decbfffffffbb7aafe1e1f8100eabf87ffc5fbbfd54571403eeff5feb1778fb9ebff8fffebfe757fe
  | 7, 2 => 0xfebfe50574403faff9feb17fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff57fefbbfd7e7f97dfeeff5fffbffffffdddf7b2fffffffeedffffffffffffffffffffffe44ab5f9fe420fbbfd207e0
  | 7, 3 => 0xfebfe7affe7ff78fb9d5efaf7efffffffbafffffa07f8ffffffd7f5c03ffffffff17ffffffffffffffffffffffffffffffffffffffffffffd78f18abe78285e3c6757b4fffd67ff9e7ff7df19d5efbeeff5f9fe5f7912ad4052a
  | 7, 4 => 0x8448a999a68231932a8064275ebfffffebafffffb57fcffffffffffffe75ebf55cfb7dfbfffffe28ffffff57f4956afd557580255abe00003eeff5f9fe5f7b9bbd5ff6ffffffffffffffffffffffffffdd5ffb6dfffff757ffff
  | 7, 5 => 0xffffff777decaf7eff7f9b7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4a3c00050000128f01d4a13eeff5f9fe5f7fbbfd7ffefeabf85056040200aa100003ffffffffffffffffffffff
  | 7, 6 => 0x4a3c02878035c00a010142bfffffffffffffffffffffffebfe7affe7fe50ab9014ebfaff9e1fd1d7febfe7ffcffff757fedb7fef7cd57fdfe55abff5fd600fffffa07c0ffffffffffca3fffff81fc000a00a1e00004a3c020780
  | 7, 7 => 0x7fbf76efdf7fd7cf9dd5efa55a19ffe7828fffd6207f0ffffd7fffb7ffffff5ffffd78f1889c70b25e3c6756acffd50550004025500100003fffff555d700bdfbfdfa455e3c60051400050a1900003ffdd5ffb6dfffff757ffff
  | 7, 8 => 0xffffffffffffffffffffffffffffdddf720fffffffee5ffffffffffffef7eff01debfffffffffffffffffffffffffffffffffffffffffffffffdd55514500fff757fac5b9bbd7e7f96cbeeff4fffb600aa1e1f8000802a800500
  | 7, 9 => 0x50a18abe78281428600530
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 90 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 90 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 969 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 969 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 969 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 969 then wireAt i else 0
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
  | 6 => 37
  | 7 => 241
  | 8 => 104
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfcae589dfca9e179f717deabf2a82fc4ed93b898e7bd566ed8aa864bd3960f1fd2db946dca036e86b0165148a6f24b8da1ddd461a1d039e39aef8e7b8f9c8d7d8f04c1ba8ab13d717aab8b4e779c3eb175a14cd671c0fdb46d8dc5216aebe5e569e10ce759dc7d0d58b8397f53cfd6585353376c479d109a47571cdb3d83a5a93cfdaff03a7ef8e4302b01d41cf3d3140c7a1ccd
  | 7, 0 => 0x33e5cd2932f7a626327e91ab3206d5b731e429142ff1a14d2fab20bf2eecde952e51cea52dc2b55f2d2626e52ca043cc2c6796e52bb7946e2a52b6292a0e87c729a144a828370b722795f4ba278a8ea827658a0527531fb926cf67d3249f76b32398168022ad9193228d49a220e5525020cdd001202c095d1c70dd7c1838238b1677a1761634d81613b00445130cb9c81268610c12344f22122108601137c776101383e81002ae950fd0eae90f3ad1d20f352e630db22c3a0c55f65b0b9916730aacf1fd0a8dbed60a27a3d7091783d60894833f080d9ecc07c4f17b074f5184060a6a3f04f27c6e0469870f045d2b9c0286d2bd00fe0bba00ddacaa002bd691
  | 7, 1 => 0x7ef40c837e1a41d17ddf8e827d6d98b07bad60697b2df68d758fe13d722f1a6070c409cc7050e3036d9071996d0f56f16d08a03067fe6ecb668d86cd64b2fce363e0daa3638ebfe462ccf2c4617e618d60fd27c85fc444005f58cc9f5f0aed525e7a48b85e542e935de27cf55d2738d75b2b974659b50b98592b844c58ff5b21588dd5fc543f07e953f4d4284ff74e764fee32ef4d51dbb64c76b6584c0c4f124a4638e34a1cc89e4989468949632c6446f7d7e646a5bd27449cab7f447f0811421dfd193f341a963f30f0a73e29e5f33d79f0be3d0d0d823c7aba583c5a87423b7ba0d23a13611739b588833976f41c3926d0fb37230fee36fff84636e9b4de
  | 7, 2 => 0xc03691f8bf9f569dbf9eb5febe31eb63bdde9a4abd0f724abbacd4a2b99d2edcb98de3f4b883a0bab7599c14b73af671b1bad7c1b14e9730b14d27d4affadb47af18598aae532b4aadb31973ad3c9579ac653bfbab658904a8ed981ba890d603a7732e94a750c4cfa5d11986a1b94fa8a13f0550a11d15f3a11191f49f1ecaed9ee8402f9ec525f09e2165459db7aeba9d693aad9d3f32d69a3a2cdd98e129c197acbdb197033c9d95c5ea9c956f33f7951d1938940676a09114064c90c31ddf9085ce4d9008a20c8faa386b8a6c67b389aeb17089a815928955c375882df26786c24f7385d32e13846045eb84288f378422344c8146080f8114bdd5800163fe
  | 7, 3 => 0xfef5b678fcef2995fb762a92fb48ea22fa66c5d8f6934b7bf5c820e0f494334ef477ebd1f473714bf2eaf353f0efa983ec3446d8eb5b6847ea27aeb4ea11fa0ee888e5d8e3d1af63e2989782e270f368dfcc4edcdf9f142bdf752a01debad3e1deaecad4de4dcd44dcf3e258dc3ecb7bdc1e7956db640746db57d808db4e918ddb126aabdaeafa2fdac79d07d8bcdf0bd7c9d0fdd70629ebd7004d53d3a96ad8d29feb48ced66d1aceb9b6ddcd221a8cccf611f9cbc0b069c7e3b267c62dc337c439c78c
  | 8, 0 => 0x95cf9faa92e93b1e9222e7708e6174548d4cfa1f8cbc55858c564a1f8a5c003186ca8c498552cf17847d64f584515c627df89e587b9511f57b42f73677cb5356762e800a75835276748f851c73ce2ab6701cc08b6ffad12e6fdeeb23687be4eb6673a3f364fe0ced62c0d36d60e283725d931383586cdc5d55eec6f453064a7250a5f51e4999d4f84518904744bce07c41063c8740c7e7073ef80327375cae673674907335758c3a353ad8eb31cd2cc22dbc729b29d9da5e298a64c9281f543524ebbc021aea0a4d1a017ca4166637bb15d593211583786213753dcd134c04e30f1efb710e0eabe20dd52f7609cffd82053879fc0373a72900e490f200e34df1
  | 8, 1 => 0xfb7dff07f6288c93f4d53b27f4062968f3b5d1abf27bd459f110d2ecf08bbb4af023cf4bea6b2033ea52f08fe6c5ad87e04b7191def13f23dbe4cf51d9ce1a0cd98aad38d8a178c2d33ae6d7d037d80ccf539ec1cad798a1c8d4d1d4c6961c3bc57106b6c319c056c2838668bf203be4beaa9bedb8c5c946b2f317fab1c03c6daec60e88ad8c860fad5b52d7ad2b887fad236b49a31aba409db4285596d0746a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x8010080100801008010080100801008010080100801008010080100801008010080100801008010080100801008010080100801008010080100801008010080100801008010080100801008010080100
  | 6, 1 => 0x8010080100801008010080100
  | 7, 0 => 0x80100801000000000000000000000000000000000000080100000000000000000000000000000000000000000000000000008010000000000000000000000
  | 7, 1 => 0x8010000000000000000000000000000000000000801000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 7, 2 => 0x80100000000000000000000008010080100000000000000000000008010000000000000000000000000000000000000000000000000000000000000000000
  | 7, 3 => 0x8010000000
  | 7, 4 => 0x8010000000000000000000000
  | 7, 5 => 0x80100000000000000000000000000000000000000000000000000000000000000000000000000000801000000080100000000000080100000000000080100801000000000000
  | 7, 6 => 0x80100801000000000000000000000000000000000000000000000000000000000000000000000000000008010000000000000000000000000000000000000
  | 7, 7 => 0x801000000000000000000000000000000000000000000000000000000000
  | 8, 0 => 0x0
  | 8, 1 => 0x0
  | 8, 2 => 0x0
  | 8, 3 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_720 : ∀ i, 720 ≤ i → i < 731 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 720 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 731 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 (range_split z6_192 z6_208)) (range_split z6_224 (range_split z6_240 z6_256))) (range_split (range_split z6_272 (range_split z6_288 z6_304)) (range_split z6_320 (range_split z6_336 z6_352))))) (range_split (range_split (range_split (range_split z6_368 z6_384) (range_split z6_400 (range_split z6_416 z6_432))) (range_split (range_split z6_448 (range_split z6_464 z6_480)) (range_split z6_496 (range_split z6_512 z6_528)))) (range_split (range_split (range_split z6_544 (range_split z6_560 z6_576)) (range_split z6_592 (range_split z6_608 z6_624))) (range_split (range_split z6_640 (range_split z6_656 z6_672)) (range_split z6_688 (range_split z6_704 z6_720))))))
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
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2240 : ∀ i, 2240 ≤ i → i < 2256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2256 : ∀ i, 2256 ≤ i → i < 2272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2272 : ∀ i, 2272 ≤ i → i < 2288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2288 : ∀ i, 2288 ≤ i → i < 2304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2304 : ∀ i, 2304 ≤ i → i < 2320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2320 : ∀ i, 2320 ≤ i → i < 2336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2336 : ∀ i, 2336 ≤ i → i < 2352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2352 : ∀ i, 2352 ≤ i → i < 2368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2368 : ∀ i, 2368 ≤ i → i < 2384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2384 : ∀ i, 2384 ≤ i → i < 2400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2400 : ∀ i, 2400 ≤ i → i < 2416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2416 : ∀ i, 2416 ≤ i → i < 2432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2432 : ∀ i, 2432 ≤ i → i < 2448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2448 : ∀ i, 2448 ≤ i → i < 2464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2464 : ∀ i, 2464 ≤ i → i < 2480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2480 : ∀ i, 2480 ≤ i → i < 2496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2496 : ∀ i, 2496 ≤ i → i < 2512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2512 : ∀ i, 2512 ≤ i → i < 2528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2528 : ∀ i, 2528 ≤ i → i < 2544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2544 : ∀ i, 2544 ≤ i → i < 2560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2560 : ∀ i, 2560 ≤ i → i < 2576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2576 : ∀ i, 2576 ≤ i → i < 2592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2592 : ∀ i, 2592 ≤ i → i < 2603 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 2592 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2603 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 z7_576) (range_split z7_592 (range_split z7_608 z7_624)))))) (range_split (range_split (range_split (range_split (range_split z7_640 z7_656) (range_split z7_672 (range_split z7_688 z7_704))) (range_split (range_split z7_720 z7_736) (range_split z7_752 (range_split z7_768 z7_784)))) (range_split (range_split (range_split z7_800 z7_816) (range_split z7_832 (range_split z7_848 z7_864))) (range_split (range_split z7_880 z7_896) (range_split z7_912 (range_split z7_928 z7_944))))) (range_split (range_split (range_split (range_split z7_960 z7_976) (range_split z7_992 (range_split z7_1008 z7_1024))) (range_split (range_split z7_1040 z7_1056) (range_split z7_1072 (range_split z7_1088 z7_1104)))) (range_split (range_split (range_split z7_1120 z7_1136) (range_split z7_1152 (range_split z7_1168 z7_1184))) (range_split (range_split z7_1200 (range_split z7_1216 z7_1232)) (range_split z7_1248 (range_split z7_1264 z7_1280))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1296 z7_1312) (range_split z7_1328 (range_split z7_1344 z7_1360))) (range_split (range_split z7_1376 z7_1392) (range_split z7_1408 (range_split z7_1424 z7_1440)))) (range_split (range_split (range_split z7_1456 z7_1472) (range_split z7_1488 (range_split z7_1504 z7_1520))) (range_split (range_split z7_1536 z7_1552) (range_split z7_1568 (range_split z7_1584 z7_1600))))) (range_split (range_split (range_split (range_split z7_1616 z7_1632) (range_split z7_1648 (range_split z7_1664 z7_1680))) (range_split (range_split z7_1696 z7_1712) (range_split z7_1728 (range_split z7_1744 z7_1760)))) (range_split (range_split (range_split z7_1776 z7_1792) (range_split z7_1808 (range_split z7_1824 z7_1840))) (range_split (range_split z7_1856 (range_split z7_1872 z7_1888)) (range_split z7_1904 (range_split z7_1920 z7_1936)))))) (range_split (range_split (range_split (range_split (range_split z7_1952 z7_1968) (range_split z7_1984 (range_split z7_2000 z7_2016))) (range_split (range_split z7_2032 z7_2048) (range_split z7_2064 (range_split z7_2080 z7_2096)))) (range_split (range_split (range_split z7_2112 z7_2128) (range_split z7_2144 (range_split z7_2160 z7_2176))) (range_split (range_split z7_2192 z7_2208) (range_split z7_2224 (range_split z7_2240 z7_2256))))) (range_split (range_split (range_split (range_split z7_2272 z7_2288) (range_split z7_2304 (range_split z7_2320 z7_2336))) (range_split (range_split z7_2352 z7_2368) (range_split z7_2384 (range_split z7_2400 z7_2416)))) (range_split (range_split (range_split z7_2432 z7_2448) (range_split z7_2464 (range_split z7_2480 z7_2496))) (range_split (range_split z7_2512 (range_split z7_2528 z7_2544)) (range_split z7_2560 (range_split z7_2576 z7_2592))))))))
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
private theorem z8_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1376 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1392 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split z8_288 (range_split z8_304 z8_320))))) (range_split (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 (range_split z8_384 z8_400))) (range_split (range_split z8_416 (range_split z8_432 z8_448)) (range_split z8_464 (range_split z8_480 z8_496)))) (range_split (range_split (range_split z8_512 z8_528) (range_split z8_544 (range_split z8_560 z8_576))) (range_split (range_split z8_592 (range_split z8_608 z8_624)) (range_split z8_640 (range_split z8_656 z8_672)))))) (range_split (range_split (range_split (range_split (range_split z8_688 z8_704) (range_split z8_720 (range_split z8_736 z8_752))) (range_split (range_split z8_768 (range_split z8_784 z8_800)) (range_split z8_816 (range_split z8_832 z8_848)))) (range_split (range_split (range_split z8_864 z8_880) (range_split z8_896 (range_split z8_912 z8_928))) (range_split (range_split z8_944 (range_split z8_960 z8_976)) (range_split z8_992 (range_split z8_1008 z8_1024))))) (range_split (range_split (range_split (range_split z8_1040 z8_1056) (range_split z8_1072 (range_split z8_1088 z8_1104))) (range_split (range_split z8_1120 (range_split z8_1136 z8_1152)) (range_split z8_1168 (range_split z8_1184 z8_1200)))) (range_split (range_split (range_split z8_1216 z8_1232) (range_split z8_1248 (range_split z8_1264 z8_1280))) (range_split (range_split z8_1296 (range_split z8_1312 z8_1328)) (range_split z8_1344 (range_split z8_1360 z8_1376)))))))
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

def target (x : Fin 7 → Bool) : Bool := (340281717946966995323981223097819725824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [16, 15]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102193__k11_aux

theorem PEqualNP.Outside.V_meta_102193__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281717946966995323981223097819725824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281717946966995323981223097819725824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102193__k11_aux.upper, PEqualNP.Outside.V_meta_102193__k11_aux.lower⟩
