import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102632__k11_aux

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

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffff00ff000000ffffff0000000000ffffff00ff000000ffffff0000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_91 : Nat := 0xf0f0f0f000000000f0f0f0f
def goal_91 : Nat := 0xffaacc00ffaacc008888000088880000ffaacc00ffaacc008888000088880000
def roots_91 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffff00ffaa0000ffffff0000000000ffffff00ffaa0000ffffff0000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffff0fff0f0f0ffffff0000000000fffffff0fff0f0f0ffffff0000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffff00ff00cc00ffffff0000000000ffffff00ff00cc00ffffff0000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfffafcf0fffafcf08888000088880000fffafcf0fffafcf08888000088880000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffff00ffaacc00ffffff0088880000ffffff00ffaacc00ffffff0088880000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffff0fffaf0f0ffffff0000000000fffffff0fffaf0f0ffffff0000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffff0fff0fcf0ffffff0000000000fffffff0fff0fcf0ffffff0000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffff0fffafcf0ffffff0088880000fffffff0fffafcf0ffffff0088880000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_120
def pairsG : List (Nat × Nat) := [(8, 40), (16, 48), (24, 56), (24, 88), (32, 40), (32, 48), (72, 88), (72, 104), (80, 88), (80, 112), (96, 104), (96, 112)]
def r1sG : List Nat := [8, 16, 24, 24, 32, 32, 72, 72, 80, 80, 96, 96]
def r2sG : List Nat := [40, 48, 56, 88, 40, 48, 88, 104, 88, 112, 104, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [105863701868584, 105657409218608]
def xsM : List Nat := roots_120.map (· &&& dom_120)
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3ba6780b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080808000000000808080800000004040000040400000404000004040002000200020002000200020002000201010101010101010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 121 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc3030e0cdfc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xeb7b6e5ddfc8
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_120 == dom_120) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_120 goalM u ys) : RunD dom_120 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_120 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_91
def pairsG : List (Nat × Nat) := [(3, 19), (10, 74), (11, 27), (11, 75), (17, 19), (17, 81), (18, 19), (24, 88), (25, 27), (25, 89), (26, 27), (26, 90), (65, 81), (66, 74), (67, 75), (67, 83), (72, 74), (72, 88), (73, 75), (73, 89), (80, 81), (80, 88), (82, 83), (82, 90)]
def r1sG : List Nat := [3, 10, 11, 11, 17, 17, 18, 24, 25, 25, 26, 26, 65, 66, 67, 67, 72, 72, 73, 73, 80, 80, 82, 82]
def r2sG : List Nat := [19, 74, 27, 75, 19, 81, 19, 88, 27, 89, 27, 90, 81, 74, 75, 83, 74, 88, 75, 89, 81, 88, 83, 90]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [27536265398803, 80312018211658]
def xsM : List Nat := roots_91.map (· &&& dom_91)
def goalM : Nat := goal_91 &&& dom_91
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7083f37a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f0f0000f000f00000000000f000f00c0c0c0c000000000c0c0c0ca0a0a0a000000000a0a0a0af0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 92 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf00ff00f0f8ec0ec4f0cd33dfff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa9ff5af6f8ec5ed5f5cd77dfffaaa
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_91 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_91 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_91 == dom_91) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_91 goalM u ys) : RunD dom_91 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_91 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_91 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_91 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_91 roots_91 goal_91 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_91 goal_91 := by
    have h0 : isConstB dom_91 goal_91 = false := by decide +kernel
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

end S_91

theorem low_91 : Lower dom_91 roots_91 goal_91 6 := S_91.noCircuit

theorem low_121 : Lower dom_121 roots_121 goal_121 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2020202020202020202020202020202, 80, 81)] (by decide +kernel) (by decide +kernel) low_120

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x10101010101010101010101010101010, 64, 68)] (by decide +kernel) (by decide +kernel) low_120

def isoMv_122 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_iso isoMv_122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121

namespace S_95
def pairsG : List (Nat × Nat) := [(3, 19), (4, 68), (5, 69), (6, 70), (7, 23), (7, 71), (10, 74), (11, 27), (11, 75), (12, 76), (13, 77), (14, 78), (15, 31), (15, 79), (17, 19), (17, 81), (18, 19), (20, 84), (21, 23), (21, 85), (22, 23), (22, 86), (24, 88), (25, 27), (25, 89), (26, 27), (26, 90), (28, 92), (29, 31), (29, 93), (30, 31), (30, 94), (64, 68), (65, 69), (65, 81), (66, 70), (66, 74), (67, 71), (67, 75), (67, 83), (72, 74), (72, 76), (72, 88), (73, 75), (73, 77), (73, 89), (80, 81), (80, 84), (80, 88), (82, 83), (82, 86), (82, 90)]
def r1sG : List Nat := [3, 4, 5, 6, 7, 7, 10, 11, 11, 12, 13, 14, 15, 15, 17, 17, 18, 20, 21, 21, 22, 22, 24, 25, 25, 26, 26, 28, 29, 29, 30, 30, 64, 65, 65, 66, 66, 67, 67, 67, 72, 72, 72, 73, 73, 73, 80, 80, 80, 82, 82, 82]
def r2sG : List Nat := [19, 68, 69, 70, 23, 71, 74, 27, 75, 76, 77, 78, 31, 79, 19, 81, 19, 84, 23, 85, 23, 86, 88, 27, 89, 27, 90, 92, 31, 93, 31, 94, 68, 69, 81, 70, 74, 71, 75, 83, 74, 76, 88, 75, 77, 89, 81, 84, 88, 83, 86, 90]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [90285012108369, 80329261139018, 27536265398803, 80393450767448, 23121039477267, 80329265189706]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfe90c564b6d73b30981c673a83d52acc755dd7705364a21337a98d65
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaaaff00ff000000000000000000ffff000000000000ffff0000ff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccaaaa000000000000aaaa0000ffffffff0000000000000000
  | 0, 1 => 0x3333333300000000333333330000ffff000000000000ffff5555555500000000555555550000000000000000ffffffff00ff00ff0000000000ff00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5437c064327b065432a069543276532780653270665432106
  | 7, 0, 0 => 0x5432706
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38e6318cf5b503f0000000000fc000ffffc00003f00ffc03fc000000f83e3e3ee00f8c63139f900000318cc000fffff00000000
  | 0, 1 => 0x1ff0739cec60603fff00003ffffc719ce730a4a00000fffffffffc0ff003fc03f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x278e6739df5b593f50ad402f40fe484ffffd09193f50ffc03fc04922bf83e3e3ee09f8d6b579f926084739dd091fffffad6aaf6e
  | 0, 1 => 0x1f607294a860601b7b00002f6ed87198c620a4a00000529550916c0af003fc03f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xdc0183aa7043c7682045feb618fa2dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_91 roots_91 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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

namespace S_123
def pairsG : List (Nat × Nat) := [(3, 19), (8, 40), (9, 41), (10, 42), (10, 74), (11, 27), (11, 43), (11, 75), (16, 48), (17, 19), (17, 49), (17, 81), (18, 19), (18, 50), (24, 56), (24, 88), (25, 27), (25, 57), (25, 89), (26, 27), (26, 58), (26, 90), (32, 40), (32, 48), (33, 41), (33, 49), (34, 42), (34, 50), (35, 43), (35, 51), (65, 81), (66, 74), (67, 75), (67, 83), (72, 74), (72, 88), (72, 104), (73, 75), (73, 89), (73, 105), (80, 81), (80, 88), (80, 112), (82, 83), (82, 90), (82, 114), (96, 104), (96, 112), (97, 105), (97, 113), (98, 106), (98, 114), (99, 107), (99, 115)]
def r1sG : List Nat := [3, 8, 9, 10, 10, 11, 11, 11, 16, 17, 17, 17, 18, 18, 24, 24, 25, 25, 25, 26, 26, 26, 32, 32, 33, 33, 34, 34, 35, 35, 65, 66, 67, 67, 72, 72, 72, 73, 73, 73, 80, 80, 80, 82, 82, 82, 96, 96, 97, 97, 98, 98, 99, 99]
def r2sG : List Nat := [19, 40, 41, 42, 74, 27, 43, 75, 48, 19, 49, 81, 19, 50, 56, 88, 27, 57, 89, 27, 58, 90, 40, 48, 41, 49, 42, 50, 43, 51, 81, 74, 75, 83, 74, 88, 104, 75, 89, 105, 81, 88, 112, 83, 90, 114, 104, 112, 105, 113, 106, 114, 107, 115]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [80312018211658, 11417404583976, 19118129957395, 27913178261552, 80690931183656, 27913181860689, 27914222970928, 27536265398803, 27914222129427, 38531534703144]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 2
  | 6 => 55
  | 7 => 31
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x971a68032a28de5e
  | 6, 0 => 0xf3ef82cae9f1b767e9e206b9dfe43b56dedcc2c7dead62f0dd4895a6dab825c0d717d1f4d3b69d02cd1a0691ccdeb539c9fc9a2dc9182312c2e0e9d6c22340a3b8f93e9fb82792ccb277a1daae29c769a82368bca765bf89a500a0ad9edcd3239662dc6194c5e564936c464f8e901a0d8e2dc6118d855c838c6510fe7373bd0372b613d05f2f82615ebc9a965d4e36415b96ae205531b6fe54af1e85435caf9d41e4e9c03eb0634e3ad62f1f3a7435e438bbc30437abcd0536ee23d232ea681a289f2e831ea163201e0cd57a15e7169a15296d6705c48a2b012ff42d
  | 7, 0 => 0xe8ecd955daef8eb2da6193ead717d1f4cd1a0691c8bc1351b313b80cb25c8577a097e20390717f2f7dacd9be739f5dad60d528e8569c0c2d55de62fa41e4e9c0418bafcc3f074be33a0d165439f6e67134901c96344d270631d42deb2a4cf9df23b408a9202033551a1e1dce17019fdc0d8d18330d6fd83d05e26ce3
  | 8, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f000f000f000f000ff0f0f0f0f0f0f0f0f0f0f0f00000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cf0f0f0f0a0a00000f0f0f0f0a0a0000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xa0a00000a0a00000a0a00000a0a00000000f0f00000f0f00000f0f00000f0ff0f0f0f000000000f0f0f0f0f0f0f0f00000000f0f0f0f000000000f0f0f0f5050505050505050505050505050505f0f0f0f000000000f0f0f0f00000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a3030303030303030303030303030303
  | 0, 2 => 0xf000f000f000f000000000000000000f0f0f000f0f0f0000000000000000005050000050500000505000005050000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000f0f0f0fa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0ff0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0000000000000000f0f0f0f0f0f0f0f
  | 0, 3 => 0xf0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0000000050505050000000005050505f0f0f0f0f0f00000f0f0f0f00000000f0f0f000f0f0f000f0f0f000f0f0f00f0000000f0000000f0000000f000000f0f00000a0a00000f0f00000a0a0000f0a0f0a0f0a0f0a0000000000000000f0f0f0f0f0f0f0f0f000f000f000f00
  | 0, 4 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cf0f0f0f0f000f000f0f0f0f0f000f00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af0f0c0c0f0f0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0f0f00000f0f0000f0f00000f0f000000000000000000000000000030303030000000003030303f000f000f000f000f000f0000000000
  | 0, 5 => 0xf0f0f0f0f0f00000f0f0f0f0f0f0000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0af0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xc608115440c20405
  | 6, 0, 0 => 0x1028114939802821491c0600a0811495180282045253600428204f018028204548060021491cc018018a0852476011282048018040a08114f600a0453ce018034a081149600204920c018018a081248600428204b01802822481c06
  | 6, 0, 1 => 0xa71b149018040a081248600a09a045018028214f1c0600a0811496580282605257600a081149598028124838060020452cc018018a08114b601010a081258028214b1c060032820450180282045540600428124e018044a0851c06
  | 6, 0, 2 => 0xa081261018040a081149600628280525802811493806010081149318010a0891c0600a08115f018004524e3006006281149398028204578060102821491d9d282045240700a1491ce018008114f30060062820453d802811523806
  | 6, 0, 3 => 0x40a08114b600a0452ce0180411282045601128114e0180282064240600a0a014901802a30452626
  | 7, 0, 0 => 0xa0852470191282045240728206814901ca08114902272829c114901ca081149380740a08114901ca0816c5240798a08114901c4282045240700a081248018a0811491c072820452405dca702045240728260114901ca0a50452407
  | 7, 0, 1 => 0x10a0812406b0a08114901caac20452407010282045258028114938062a308114901c6282045240700a08114f018a08116a24072a908114901c02820452c060112820450180282045240600204524c018018a0811496
  | 8, 0, 0 => 0x2820452406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffc0fff00fc07fffffffc00000f0e00ef0e0c3e7ff803bff830f9ff0000ff1c380003f00003fff000003f000ff03fbfffffc0000000
  | 0, 1 => 0x1c3803fc0ffffc000ffff0000fffffffc03fffc03fffff33fc7233e3c46bfc0003fc00000cc038dcc1c3b943c7fc43c7cf06
  | 0, 2 => 0x3f00000000003ffc0000000000fc0000e3c403c3f038000000000000000fffffffc0ffffc70effff038dff1c3b94000003fffffff
  | 0, 3 => 0xcc03fdcc1c3b9403f1c8038f11afffc00ff00000003ffc003ffffe00000000ff00000000000070e00cc03fd00000003fffffc03fc0fe
  | 0, 4 => 0xf0e3fef0ffc3fffc0fc3fffc0fecc03fdccff3bffc3f03bc3830f9ffffff00fffc0003f0000000000001ff1001f3c18000fc00000000
  | 0, 5 => 0x3fff003fffff00f0fc0ef0ffffe7ffffff3070ee5ccff8dccffff97ffffffc3830f9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaab409aa00fc07ffffffff6eddef0e09ef0e4cbe7ffcb7bffb77ffffb749ff7dfdbeabf4a6abfff21554bf655ff03fbfffffc0248890
  | 0, 1 => 0x882509883c7885540b5954000deff9240ff6dddbc01b6fc02d9ab133d87233c3846bfe4903fd2654ecc278dcc3c7b943c7d843c6cd06
  | 0, 2 => 0x554bf600920243fffffc024889022d82022c38403ebf6fc024889000000000244887749f7f74f1effffb7cdff7dffbc000003fdb776f
  | 0, 3 => 0xdd6fffccbe7bd40120c80208010ffff69ffdbb53bfffffffffffff00492000ff0082aad426a9f7f21dd6fff00922243fffffd57fc8fe
  | 0, 4 => 0xf5ebfef5ffcbffff6fdbfffe5fedd6fffddff7bffebf6ffc3dbaf9ffffffaafffec6abf4a40248800000d2100122001552fd9576c0de
  | 0, 5 => 0x3fffda7fffff6ffafdbffaffffe7ffffff32f9ef5eeffadeeffff97ffffffc3dbaf9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 45 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 45 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 45 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 45 then wireAt i else 0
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
  | 6 => 44
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfd0a4722fbb70e1af2b78cc7edf9ddc2e8ecd955deb3bc9addf61367d4ccd2b4d1a44cfad02a02b7c19369e0bd59e7d6bad819c4ba12d2b8b71ac66cb37edee2b25c8577a22e638c92fbb26a849e699d7dacd9be7d0f120e7a82c5b9739f5dad71a78fe4696640f268a897bf62b20a1860d528e8569c0c2d56641f7555de62fa4ba5463f4819b5bd3cf7e42b2c3c2ef52630013825f99cd3202033551ff75add1f05e4e407cc8ec406d6224f06381e05
  | 7, 0 => 0xe388f41bce6c705ec8901368acf257f69c90aff18dcd670d8048d7967d4e94aa60128e285f6186d85ae762a94e9cd5044b992bdd2748436a11d9147d01e41728
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x481612e92a9d0660
  | 6, 1 => 0x2aa801
  | 7, 0 => 0x4842d609
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 2 => checkCutEntry dom_91 roots_91 6 s ws hint
  | 3 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 55 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 55 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 31 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 31 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_123 goal_123 := by
    have h0 : isConstB dom_123 goal_123 = false := by decide +kernel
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

end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 9 := S_123.noCircuit

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222222222222222222222222222, 80, 81)] (by decide +kernel) (by decide +kernel) low_124

def isoMv_126 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_iso isoMv_126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 19), (4, 68), (5, 69), (6, 70), (7, 23), (7, 71), (8, 40), (9, 41), (10, 42), (10, 74), (11, 27), (11, 43), (11, 75), (12, 44), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 48), (17, 19), (17, 49), (17, 81), (18, 19), (18, 50), (20, 52), (20, 84), (21, 23), (21, 53), (21, 85), (22, 23), (22, 54), (22, 86), (24, 56), (24, 88), (25, 27), (25, 57), (25, 89), (26, 27), (26, 58), (26, 90), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (30, 31), (30, 62), (30, 94), (32, 40), (32, 48), (33, 41), (33, 49), (34, 42), (34, 50), (35, 43), (35, 51), (36, 44), (36, 52), (36, 100), (37, 45), (37, 53), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (64, 68), (65, 69), (65, 81), (66, 70), (66, 74), (67, 71), (67, 75), (67, 83), (72, 74), (72, 76), (72, 88), (72, 104), (73, 75), (73, 77), (73, 89), (73, 105), (80, 81), (80, 84), (80, 88), (80, 112), (82, 83), (82, 86), (82, 90), (82, 114), (96, 100), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113), (98, 102), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115)]
def r1sG : List Nat := [3, 4, 5, 6, 7, 7, 8, 9, 10, 10, 11, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 15, 16, 17, 17, 17, 18, 18, 20, 20, 21, 21, 21, 22, 22, 22, 24, 24, 25, 25, 25, 26, 26, 26, 28, 28, 29, 29, 29, 30, 30, 30, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 36, 37, 37, 37, 38, 38, 38, 39, 39, 39, 64, 65, 65, 66, 66, 67, 67, 67, 72, 72, 72, 72, 73, 73, 73, 73, 80, 80, 80, 80, 82, 82, 82, 82, 96, 96, 96, 97, 97, 97, 98, 98, 98, 99, 99, 99]
def r2sG : List Nat := [19, 68, 69, 70, 23, 71, 40, 41, 42, 74, 27, 43, 75, 44, 76, 45, 77, 46, 78, 31, 47, 79, 48, 19, 49, 81, 19, 50, 52, 84, 23, 53, 85, 23, 54, 86, 56, 88, 27, 57, 89, 27, 58, 90, 60, 92, 31, 61, 93, 31, 62, 94, 40, 48, 41, 49, 42, 50, 43, 51, 44, 52, 100, 45, 53, 101, 46, 54, 102, 47, 55, 103, 68, 69, 81, 70, 74, 71, 75, 83, 74, 76, 88, 104, 75, 77, 89, 105, 81, 84, 88, 112, 83, 86, 90, 114, 100, 104, 112, 101, 105, 113, 102, 106, 114, 103, 107, 115]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [108916734437450, 90285012108369, 31951491387667, 80433234063400, 107865189265448, 23257501346096, 80329265648458, 43006738049072, 42946758586922, 90474143557720, 80312081531978, 80393450767448, 108977435256880, 27913245633584, 80329261665354, 40807832236072, 27536265398803, 41842952908840, 90285737133075, 41910545224496, 43005764047697]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 2
  | 6 => 31
  | 7 => 486
  | 8 => 506
  | 9 => 39
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x576c5f4f
  | 5, 0 => 0xf6fd5b29c275bfed
  | 6, 0 => 0xfed3f6a6f5d78a13f0e03319e704dad0e1b977bcc9439cb4bc1f5cbbb96108cfb7a360b3b1c02771af913678a88288719d481ffd8bd8cb4c8b91ea708b72df23789afcba745bab1764de89966206bbc74a722e71469370bb4662bcc83701c37133d4985530d6b87e2f8bfbc22be0c54f19c660a803eb20ac01114b0a
  | 7, 0 => 0x267a268c25511d40245a8f77233564472277646122324d6c21f97daf218e6eda20f4be77207ba2a31e483a121e01f7391d524b421d18c2e81caf01861c1b4f211be5404a1bcad3701abab8251a609bfb1a4f9eb119f6988819d173c1175e0d31165ad6cc163044fe158ea45c14e9bf22124f981e123adc0e107ee1450f6354fd0f4c529b0eda3acc0ed12a420cd661dd0cab9a5c0c8d03de0c33e2950b4e86960a9cbbfd09380fd408ff05a50891d3ec08756717086f3aa90854b33407f001d106de8197067e8d70061fa53005d95f5205b0d54a0569561903d63cb30380f975034829b803456bf602f837d30217f6ea01f2ab5901c0a2e70026efe000173993
  | 7, 1 => 0x468fdf54467018b64603dc304474265b446036eb438e6b2c436df6ca4128b858406ff8b63fbe81843f8ec7693f1870c53ea6761b3e5784fc3e1f98ac3dff59f23da1925e3d8a41553d6d90453d57ec1e3cc63f523b8dcaae3af7f12a3a67699539db5d6439ab11f43900f2a837dbbf0e375409f436ae324036812999347febe234646c673422af8e336bcf1033153461329f6aa4328181fc3245056c32111a5b31fd01b231a40be030c187482f3605002ec3067e2eae8b412ea2529b2e25c9652dce62892cf7359b2cb0f75e2c6298142c46766c2b6264c429ffda8d29c92c4f295b61562891e9e228453d972839bed8279c0d672792ed33274327e327240e7a
  | 7, 2 => 0x6a37df8969d17f0b6983ba13698375266938c5786931d89668f20d476788e50e67626fc1675cdf6967429e4466c92d0466028f3c6546d6d4640ea7736403b65763e896a26309a56b62fa3f2960b4ef9f60ae44c55ef15f8d5e0501665cb26b3c5bc1c96e5b5bdba75a3f1ea55a25d20559f28e5759b96e7759a76ea158c271c2577b60b056b5173b5462dc165455a115541c01f053d021ab53be1ef9528bda6c517d032a512a4ed8505c8c794fe2b4ad4fdeef984f9ad1f84ee0a3f94deb255e4da15a284d9dd3c94d745a754cbfb1264cafc42b4c940c4e4b526d134af7ca634a80849f4a50ca2948fb6fdc48eba98648d1af47485aadf048471d164846a500
  | 7, 3 => 0x8ac96ee189d827e9895177728943d5b0883da61f881bae09880cee868805ca0187bd0df287741d3586f2950e86c4cffe8698f625859514ce852758b68496e31e845e76be842f35f483b3d10983af0ef9834e727a8327345182cf094782649a208159c9f080e6c36080980f6f7fbbfeb07f6643967f29413b7e738c597d8ac0e57cff4c067c23b9497c0960437b4e07a07b0c71ee79decae478bfda4377ee718f776d562d76f25705763cb072754e146e74ffc07c746f70fc744c28c072cd55e771e3825271d1ec5d713c407e708c04e06f61bd9c6f2616a76e93a4626e6c0d696cae71b66c80a4fe6c1aaba86bb242846b828e3b6b71051d6af45aa56a5d6d8d
  | 7, 4 => 0xaa1d5a1caa10e2a0a92cf8e1a8b2df49a7f529a7a70f22bfa6d67604a5b70c88a544fc09a4d3afe8a3b43106a3307e98a2d4b0bba2836283a1d88848a17419bfa08d7b9ca06a69f09f73db939ef5815a9ed2da6d9e176ecb9e0341399dede79d9dbfc3e49d72880c9d46d0fb9d39b84f9c5450049b9baa649b7673659a383f6a99eba472998e81dc98d13235981f8bc4979656a2975b89c19741ea3196e4dc7b965daa89963086bf95faf2c594f202d494e3145094b35c5a94208b0a9329b468929e47d1928371ed9271097d91b6b8809113a2ba9110daea8ff1716e8fef2ab18f0e14ce8e1e958b8da15e9c8d32f1478cc120bc8c6025ef8b5f8ea98b00c48f
  | 7, 5 => 0xc8b49515c8897a0ac67ed741c6380503c62f767cc59e4248c56d8e55c537b917c4b490a1c45af3f8c38757b6c3246cf4c1d7e97bc1ae50e5c18f7aacc18604b2c0c99b53c0b3447cc047c27ebfdc2143bfba5442beb14a20bea16afebdc78934bda6d551bd8f8998bc9c0c5fbace1b3bbac6341eb8e1ccfeb8adcae5b89a4bd5b739b4d9b6d0dfbbb678c9cab6410378b5f12616b5e996d6b5a4d64fb55bb435b51d1ea2b4412d48b3dd09e5b29efa65b25f9167b20a6775b2050e1db1225d74b11cd10cb0b93c27b05ddf64affe681aafbc9d27aecd5a69ae96cd4fae59e497ae536968adc1bc9cadc0bf04ac9d4b7eac82173dac5bd2c7ac52b293ac124d99
  | 7, 6 => 0xec0c0acfeba62559eaf91bcfeab89a10ea86bbdde9d2a346e9a35f3de8bdf12de8a85c02e83f33b2e776c717e6d76521e6b13fbde5dd8716e5d3c32de523c675e4721336e43dce63e32084a6e2443485e20967a4e14ed034e0f8803fe0277a65e01c9ac7df9f5e59dda7b50cdd455094dc40dd8fdbef145fdb57c61adb2d59deda7d8061da208f12d9ec8cf9d9c766add9653f2fd8c49050d860e58bd7afbafdd74b9fccd57fef5cd57f5945d52267b9d4a27a0dd46da0e1d46a395dd42dbc0fd40d082cd39c51fed2ba8ec5d28a48fcd202a09cd1b12bfdd151425bd04e8caecf007eb0cd2dcdf1cbaf31f0cb37e1d1cb214f4fcac3a190c9f7080bc9b8d592
  | 7, 7 => 0xfde618fefdb14dcafd9c6aa0fc6db308fc09642efb9fd784fb5e3d05fb44f4a7fb0291e7faa06856f9deadd5f986b781f968ac25f8e4b3acf8b10098f86e9ce7f84907b6f7bb82e7f78595cbf6be1b59f5a78820f55246cef494a606f3667ca4f360af65f2f1d780f22a66b7f0dc5a1ff0b3f493f0af8180efeb3a30eed4678eee0d9087edb1d2a7ed828e9eed755617ed4a3ecaeca9b022
  | 8, 0 => 0x1f598dcd1f233dd11d6cc1251d6b14241cf51ab41cca14431c4f9d401bfa5e071bcad3701b7a5e6c1afe2ed51ab0bdc01a8a871e19adf713191da05119056fde18f6971718d249fc182316f1179e92531783eafc15c9f8f4155b231b1526407d13e066d313e03d4013b9b29913741cbf136fccfe127e084312034bf411afeca811aa665d1134d98b10cf47f7100673930fd78a7a0fc3b1df0f6354fd0f0eb80d0c773f860bfe0a830a944c7d0a7c280e0a6e173a0a1fa6d6091c800908f35af207c4f17b072f7f9a069910f8068a022606313f6303c5ab720335e21d030b9f2e02c61e3b029f3d03025d084f01dbcf080163536b011ae94c00cfb35b00672439
  | 8, 1 => 0x3c47a3c83bef7fd43b772aa23ac240543ab903833958a0f3386f3fd637839df336650291360eea82351f4ba5351f28e734a6bbf3340a2dc333fa8a6f33dd330933c660013380ffa73271372f32624d2e326090e2321af59831e4c1ee316461b03157935130ef0df92ecb0af82e8161812de250752dc2dfc42d85324f2d5db3a82d137bb42d0125432c07c3d52c05ae5b2b7606152b6edaf12b61d0852b1fd4852adb030f2a4383fa2a23fcd82a134ad9299e18fb28e43b1e28d33cda27b71d742770017726e769e82629e4ba25eb3ab625cf8ed2254a64ef25050bbd23d66c0123d4433c23c8f7f1224ab55921fceae3213adaef211ed87820d44a15209f6777
  | 8, 2 => 0x5d2251fb5d220a4f5cf92bd15b9300ff5aa362225a718fc25a659f515a3189ca5a2ad27058e90c7558afec955843cc1457f54dac56d70d6f56cab36256bc14ea55802c59555817c95554c4da551bf51d549491a2547a381d5464510053af9a6d53a138d5536d36bc52d9dbb35297923151e8ca485193eedc5146eedb4fb656414f3dc68f4ef8d9b44ee79c974ddd2f934d4d1ae64d2c78994a80849f48812873485d335648262bfc47aa86504747e7a84729fcca467d24f3466ebc01453a4809451b37f944cc331244a1f9124464ac9d4210a9cf41579f7d4129e34b404bf1993f565a033f3c68383ea9d6383e8e344a3e70b6583d79f0be3d0801793c5a8742
  | 8, 3 => 0x79eed83c79eac4a479e8677d789c2ad677a9b5ef775fe21d7718055976f5200b7656ba3b75a338447546e97a7506df3b744b2fc673f2d57473d65445739aba4d733d97b772f0848b72b23c1772b08f16712eded370c409cc709007b36ff842d26fe72bac6efb5b9c6def1a866ddf391b6d097f346ccba2d86c3fb0cc6c2af9786c236a1669a020e9696c7d4d68cac95767c38335670c27f966a83bea66a00faf661c891c65c297b665ac0cb865a9e55465a3f96a657e3cb1653f837663edca6b62fdb3836252acaa623d59bb61c4ca0961ba2ea6611f4c9560de9ed75fdbcaf95fbbd8765ed814615ec4e5225e46c38d5e10b92b5dfdfb1f5df356535d2be626
  | 8, 4 => 0x92e0a5cc92b76c1d9258643392251e76916cbbed913ca0a89016997d8f7e85b78f76f72b8e158a828d8d8c8c8d6196138d3fc2168cf9d90f8cf5db518bfe1f158bf9ac1f8b46ae338af104c38a59084f8a4c21108a2e6d01887fc3178836d17687d44ae6878f7c00873e4523869920c38679d8ee85618e77855fe17684a4eb09847427a684554d618418d0d18379858d82912c5381a96b4a81825f16815e91d780f8674380bf2f298096d1e380761e008065600a8059a2527fd0a08c7f3218677f07cb617eb1fcf27e29b6107e1a41d17cd1c3137cc8d37b7c5b23ec7be224367be06ce07b71e4607b6994847b34b1e67b0689127a915ed17a72d5957a4a86af
  | 8, 5 => 0xb54ee1f2b5416367b359fd8cb2de2e72b2c3d893b288bb04b2716118b1b9b89cae97cbcaad3efc7bacfa78fdac857047ac040c56ac03c689aba938e9aba72f48ab8dad2dab8d39dcab623f55aaab0016aa2928b5a9167427a8fc6209a87d0737a854886da7d6ccb2a7325707a69ea38aa5efcd55a5979a20a54897d8a3bc95ada2856c09a22ad984a0cdf1f5a08a9f8fa01ea3699f7083209ee876949e937c8b9e3da5289d99e6009cc887c49c8471599c702a6a9c5450049b2729919a6fb1559a6434249a1ae87b99f3538199eba47299e605dd98a02c339856c76d97a08bf0973ed5bb971b78fa96bfd52d95f6170295beaa369575775e93ef512a936e5d7d
  | 8, 6 => 0xe052c65fe02ff8c6dffc3c88dff6d8e6df995cf2df7e4a35df752a01df632782deea97d0dd335a0edd2676c2db22e5a3db1f1e4fdb17a115db1011a3da117184d8bf007fd86244efd7575791d6324223d58cc4afd4faffb6d4a2d4acd4029aa7d3261dd9d2ef6187d2e7ae7fcf7e006acdf784aecd75390eccb1442ecb9ed109cb078035cacc134fcaada87dca6f605dca247a61c749d4ecc6d9260ec5b466f5c520b378c4fea445c4c3a943c401c7bcc35c2706c25b793ec2054b3fc1c961a3c1c7c6d9c1a17268c0b1d38bbea0b357be3cff8dbdadf2e6bc61b383bbec2fc5bb73ec4eba5dd02cb9a9397fb917cd8fb91526ddb8a6039ab89cf869b6d8d75b
  | 8, 7 => 0xff958801ff42f187fea82cddfe1aa226fe02d276fde618fefdae81a5fcfd74c7fc959272fbd7cab9fb10db2cfaea3f8cfa3b72c5fa15893bf9305a69f886cad6f7e6fda7f7705476f6b1a46cf65a6128f5d284e5f52ca743f50052a3f4a87c20f284aa95f2721ab8f2355aabf2301733f1551f9cf0ca0198f0c94cbff09436ceefd70c9eefa22a00ee5c5056ee43f5cfed4cb68cec02065ceb6e52dfeb387d72e9f35729e9b49d18e9b0e5b2e98d012ee92f5526e90c618ae7b46f4be5e6e061e5439b84e4ee52bee444d4e2e3e7eb29e3db6be9e2b31bb3e28d7487e2699555e1b418c1e0ad28e6
  | 9, 0 => 0xf4ea3e47ebbf6fd7dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2be137c31b777c4cfb398956eb2f317faabfe9dd5aa83b7faaa179779a31aba40a11191f4904481bd867a87587be7163e6aa61561586cdc5d4328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe415d5932113753dcd12859ef0120d0f3e0a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccccccc000088880000ffff0000aaaa0000ffff0000aaaa0000ff00ff00ff00ff00ff00ff00ff00ff00ffffffffccccccccffffffff88880000ffffff00ffaaff00ffffff00ffaaff00ffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffffccccccccffffffffccccccccffffffffaaaa0000ffffffffaaaa000000ff00ff00ff00ff00ff00ff00ff00ffcc33cc33cc33cc33cc33cc33cc33cc33aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffff0000aaaa0000ccccccccccccccccccccccccccccccccffffffff00000000ffffffff00000000
  | 0, 2 => 0xff00ff00ff00ffff00ff00ff00ff00fafaf0f0fafaf0f0fafaf0f0fafaf0f0000000005555ffff000000005555ffffffff0000ffff00000000ffff0000fffffff0f0f0fff0f0f0fff0f0f0fff0f0f0aa55aa55aa55aa55aa55aa55aa55aa550000000000000000ffffffffffffffff00000000333333330000000033333333
  | 0, 3 => 0xffffccccffffccccccccccccccccccccffffff00ffffff00ffffff00ffffff00aaaa0000aaaa0000aaaa0000aaaa0000ffffffffaaaaaaaaffffffffaaaa0000aaaaaaaaaaaaaaaa5555555555555555cccc3333cccc3333cccc3333cccc33330000ffff0000ffff0000ffff0000ffffffaaff00ffaaff00ffaaff00aaaa0000
  | 0, 4 => 0xffff0000ffff0000ffff0000ffff00ffffffffccccccccffffffffcccc0000ffffffffaaaaaaaaffffffffaaaaaaaaff00ff00ff00ff0000ff00ff00ff00ffffaaff00ffaaff00ffaaff00ffaaff00cccccccccccccccc3333333333333333ffff0000ffaa0000ffff0000aaaa0000ffff0000ffff0000ffff000000000000
  | 0, 5 => 0xf0f0f0f0f0f0f0f0fff0fff0fff0fff0ffffffffeeeeeeeeffffffffeeeeeeeeaaaaaaaa88888888aaaaaaaa88888888aaaa5555aaaa5555aaaa5555aaaa55550000ffff0000ffffffff0000ffff0000ffffffffffff0000ffffffff00000000ff0000ffff0000ffff0000ffff0000ffffaa0000ffaa0000aaaa0000aaaa0000
  | 0, 6 => 0xfffff0f0fafaf0f0fffff0f0fafaf0f0ff00ff00ff00ff00aa00aa00aa00aa00ffffffffffffffffffff0000ffff0000ffff0000ffff00000000000000000000ffaaffaaffaaffaaffaaffaaffaaffaacccccccccccccccc8888888888888888ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000
  | 0, 7 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee3333333333333333333333333333333300000000ffffffff00000000ffffffff5555ffff5555ffff5555ffff5555ffffffffffffffffcccccccccccccccccccc33333333333333332222222222222222aaaaffffaaaaffffaaaaffffaaaaffff000f0f0f000f0f0f000f0f0f000f0f0f
  | 0, 8 => 0xffffffffffffffffaaaaaaaaaaaaaaaacccccc00cccccc00cccccc00cccccc0088888888888888888888888888888888aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000f0f0f0f0f0f0f0f0ffffffffffffffffffffffff88888888ffffffff88888888
  | 0, 9 => 0xff00ff00ff00ff00ff00ff0000000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaa8888cccc8888cccc8888cccc8888cccc00000000555555550000000055555555ffaaffaaffaaffaa0000000000000000aaff00ffaaff00ffaaff00ffaaff00ffffffff0000000000ffffff0000000000ff000000ff000000ff000000ff000000
  | 0, 10 => 0x55555555555555555555555555555555aaaaaaaaaaaaaaaa8888888888888888aaaaaa00aaaaaa00aaaaaa00aaaaaa0000ffffff00ffffff00ffffff00ffffffffffccccffffccccffffccccccccccccccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000ccccaaaaffaaaaaaffaaaaaaffaaaaaaffaa
  | 0, 11 => 0xffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00ffffffff55555555ffffffff55555555f0f0f0f0f0f0f0f0fffff0f0fffff0f0fffff0f0fff0f0f0fffff0f0fff0f0f00000ffff5555ffff0000ffff5555ffffff00ff00ff00ff000000ff000000ff00aaaa8888aaaa8888aaaa8888aaaa8888
  | 0, 12 => 0xaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaffffffffffffffffccccccccccccccccffffccccffffcccc0000000000000000ff00ff00ff00cc00ff00ff00ff00cc00aa00aa00aa00aa00aa00aa00aa00aa0055554444555544445555444455554444fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
  | 0, 13 => 0xffffffffffffffffaaaa0000aaaa0000ffffffff33333333ffffffff33333333fff0fff0fff0f0f0fff0fff0fff0f0f0000000000000000000ff00ff00ff00ffddddccccddddccccddddccccddddcccc55550000555500005555000055550000ffffffffffffccccffffffffccccccccffffffffccccccccaaaaaaaa88888888
  | 0, 14 => 0xffffaaaaffffaaaaffffaaaaffffaaaaccccccccccccccccccccffffccccffff00550055005500555555555555555555cc88cc88cc88cc888888888888888888ffffffffcccc0000ffffffffcccc000000005555000055550000555500005555ffffffffccccccccffffffff88888888f0f0f0f0f0f0f0f0fafafafafafafafa
  | 0, 15 => 0xaaaaaaaaaaaaaaaa0000000000000000ffff0000ffff0000ffff0000aaaa0000cccccccccccccccccccc0000cccc0000ffff0000ffaa0000ffff0000ffaa0000ff00ff00ff000000ff00ff00ff000000ffaaffaaffaaffaaffaaffaaaaaaaaaaff00ff00aa00aa00ff00ff00aa00aa00005500ff005500ff005500ff005500ff
  | 1, 0 => 0xcc88cc88cc88cc88cc88cc88cc88cc88ffffffffffaaffaaffffffffffaaffaa00003333000033330000333300003333ccffccffccffccffccccccccccccccccffffccccffffccccffffccccffffcccccccc0000cccc0000cccc0000cccc0000aaaaaaaaaaaa8888aaaaaaaaaaaa888800000000000000005555555555555555
  | 1, 1 => 0xffffffffffffccccffffffffffffccccffff0000cccc0000ffff0000cccc0000ffff0000ffff0000ffff0000cccc000033333300333333003333330033333300ff00ff00ff00ff00ffffff00ffffff00ffffff00aaaaaa00ffffff00aaaaaa00aaaa00aaaaaa00aaaaaa00aaaaaa00aacccccccccccccccc0000000000000000
  | 1, 2 => 0xffffffffcccccc00ffffffffcccccc00aaaa8888aaaa88888888888888888888ffffffffaaaaaaaaffffffff8888888855555555555555554444444444444444ffffffffffaaffaaaaaaaaaaaaaaaaaafff0fff0fcf0fcf0fff0fff0fcf0fcf000000000000000003333333333333333ffffffffcc88cc88ffffffffcc88cc88
  | 1, 3 => 0xff00ff00ff00ff00ff00ffffffffffcccccccccccccccccccccccc88888888aaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffffffffffaaaaaa00ffffffffaaaaaa00ff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00
  | 1, 4 => 0xffffffffff000000ffffffffff000000ffffffff000000ffffffffff000000ff00003333000033333333333333333333ffffffffffaaffaaffffffffaaaaaaaa33333333333333333333000033330000fff0fcf0fff0fcf0fff0fcf0fff0fcf0ffffffffaaaaaaaacccccccc8888888855555555555500005555555555550000
  | 1, 5 => 0xff00ff00ff00ffffffffffffffffff33223322332233223322332233223322ccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccffffffffaaaa8888ffffffffaaaa8888ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffffffaaaaffffffffffffaaaaffff
  | 1, 6 => 0xf0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5aaaaaaaaaaaa0000aaaaaaaaaaaa0000ffaa0000ffaa0000ffaa0000ffaa0000ffffffffccccccccffffffff00000000f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000cccc0000cccc0000f0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaa
  | 1, 7 => 0xffffffffffffffffffffffffccccccccffffffffcccccccc000000000000000000330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00ffff0000ff000000ffff0000ff000000aaaaffffaaaaffffaaaaaaaaaaaaaaaaffaaffaacc88cc88ffaaffaacc88cc8888aa88aa88aa88aa88aa88aa88aa88aa
  | 1, 8 => 0xffffff00cccccc00ffffff00cccccc0000000000555500000000000055550000000000ff000000ff000000ff000000ffffffffffffffffffffffffffaaaaaaaaffffffffaaaaaaaa0000000000000000bbaabbaabbaabbaabbaabbaabbaabbaaaaaaaaaaaaaaaaaaaaaaaaaa88888888ffffccccaaaa8888ffffccccaaaa8888
  | 1, 9 => 0xaaaa0000aaaa0000aaaa0000aaaaffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ccccccccccccccccddddddddddddddddaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee00000000ffffff0000000000ffffff00fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0ffffffff55550000ffffffff55550000
  | 1, 10 => 0xffffffffff000000ffffffff00000000cccccccc88888888cccccccc88888888ff00ff00ff00ff00ff00ff00ffffffffcc00cc00cc00cc00ccccccccccccccccffffffffccccccccffff0000cccc0000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ffaaff00ffaaff00aaaa0000aaaa0000
  | 1, 11 => 0xccddccddccddccddccddccddccddccdd0000ffff0000fffffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffaaaaaaaaffff0000aaaa0000ffccccccffccccccccccccccccccccccaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffffffffffffffffffff00000000aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb
  | 1, 12 => 0xccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccf0f0f0f0f0f0f0f0f0f0fffff0f0ffffff00ff00ff00ff00ff00ff00ff000000ffffffffffccffccffffffffffccffccff00ff00cc00cc00ff00ff00cc00cc00ff00ff00ff00ff00ff00ff00aa00aa00cccccccccc88cc88cccccccccc88cc88
  | 1, 13 => 0x550055005500550055005500550055ffffffffff00ff00ffffffff00000000ffffffffffffaaaaffffffffffffaaaa00ff00ff00ff00ff00ff00ff00000000f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfc00000000000000000000ffff0000fffffff0f0f0fff0f0f00000000000000000fffaf0f0fffaf0f0fffaf0f0fffaf0f0
  | 1, 14 => 0x5555555555555555555500005555000055555500555555005555550055555500aaaa0000aaaa0000aaaaaaaaaaaaaaaaaaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aaffffffffffffccccffffffff00000000ffff000055550000ffff000055550000ffffffffaaaaaaaaffffffff00000000
  | 1, 15 => 0xffccffccffccffcc0000000000000000ffffffccffffffccffffffccffffffccffffffffffff0000ffffffffffff0000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffaa00ffffaa00ffffaa00ffffaa00ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb
  | 2, 0 => 0xffffffff00000000ffffffffffffffffffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaff000000ff0000000000000000000000ffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeee55555555555555550000000000000000ffffffffffff00000000000000000000
  | 2, 1 => 0xffff000000000000ffffffffccccffffccccffff0000ffff0000ffffffffaa00aa00ffffffffaa00aa00ffffaaaaffffaaaa0000000000000000ffff0000ffff0000ff000000ff000000000000000000000000000000ffffffff33330000333300003333000033330000ffeeffeeffeeffeeffeeffeeffeeffee
  | 2, 2 => 0xffffffffff00ff00ffffffffff00ff00ffffffffffffffffcccc0000cccc0000ff00ff00ff00ff00cc00cc00cc00cc00ff88ff88ff88ff88ff88ff88ff88ff88ffffff00ffffff00ff00ff00ff00ff00ffffffffff00ff000000000000000000ffffffffffffffffff000000ff000000ffffffffffffffffffffffffff00ff00
  | 2, 3 => 0xff00ff0000000000ff00ffffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffccccffffccccffccffccffccffccff00ff00ff00ff00ff00aa00ff00aa00ff00aa00ff00aa00ffffff00ffffff000000000000000000ffffffffffffffffffaaffaaffaaffaa33333333333333330000000000000000
  | 2, 4 => 0xffaaffaaffaaffaaff00ff00ff00ff00ffffaaaaffffaaaaffff0000ffff0000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffffffff00ff00ffffffffff00ff00ff55005500550055005500550055005500ffccffccffccffccccccccccccccccccffffff00ffffff00ffff0000ffff0000
  | 2, 5 => 0xff00ff00ff00ff00ff000000ff000000ffffffffffffffffaa00aa00aa00aa00ffff8888ffff8888ffff8888ffff8888ffffffffffffffff8888888888888888ffffffff0000ffffffffffff0000ffffffffffffffffffffcc00cc00cc00cc0033003300330033003300330033003300ffccff00ffccff00ffccff00ffccff00
  | 2, 6 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffffffff00ffffff00ffcc0000ffcc0000ffcc0000ffcc0000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeeffffcc00ffffcc00ffffcc00ffffcc00ffff0000ffff0000aaaa0000aaaa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x40180802005
  | 5, 0, 0 => 0x400c040103801808020301402006
  | 6, 0, 0 => 0x2004050082436c0004014021a058018000f07014021900300010020c00412006040080c050081c00e00040082e010482d8000f070080a160030001e02028042a006000200a010482c28c000401826050480180008010041212003000220f070080a0160003804050084000c00078380401068018000801004180b00302006020500412007
  | 6, 0, 1 => 0x40140209160018000815814020905b000540602804120060002052010482c00c0004078020914001800080082416270030004c2501014020060002004010482c48c00078380423008018000801014020b113000102102804120060003840050082400c00040180a010f801800080f04c121d0030001e1c0101402006
  | 7, 0, 0 => 0x9410020285812007000200405008ec16007000200401058c81a0070002004050082c7400700044100202804123970003c1c02028043a0070002004050482c700070002046010482c32007000441005008243a197000206e020301412007000200433008246c007000941035028041234700020043302804640070002062010482c6000700020042f0282416007000b81002028045a007
  | 7, 0, 1 => 0x44100209814120b7000200405008248e4b7000200401049283a0070007892480082416007000200423008248e007001042225040080a0970000802090e8347a007000200a012302c320070007010020280412007000080a011f9147a007000206a0500824883470002086010482c32427001041002028243a007001001002028047e007000080a010e8f87a00700044100202804123c7
  | 7, 0, 2 => 0x4410020280416327000200405008249c007000080a01049587a00700124040500824aa007000200a160487432007000203c010482ca800700020a60202804160070001402091c8647a007000200a012902ca2007000204005008243a007000200a01049403200700044100227804120b7000200443008249c427000200a011c93432007000200a0104864980070002004050087c16007
  | 7, 0, 3 => 0x20040500824c20070003c1002118043a007000200406028047c0070003c1002029801600700020be012f02c320070000846010482c7a007000440405008243a3d7001741002008241a007000200602008241600700020b802028241600700020b602028241600700020040500824b400700020020905864b20070003c100202804b0007000206a0500824ae3470001402092b8647a007
  | 7, 0, 4 => 0x200413028243a007001a4100202804160070002004050082cd00070003c10020285816007000200a0104954320070019c10020280412667000080a012302c7a007000941002008f81a0070002004050099416647000200401049601a0070003c10023180416007000200406008241a0070003c103502804163470003c100219804c40070000886010482c7a4270010422080101412577
  | 7, 0, 5 => 0x1c410020280416007000441002029c0120b700020044f008243a007000206a010482c1a34700020042300824de00700004120b068647a007001b810050082c3200700104220f040080a0b7000941002028043e00700020046d02824160070002004010482cd8427000206a050082c7c3470010410050482c320070002004600482c1a00700014020b1f0647a007000200405009acd4007
  | 7, 0, 6 => 0x1dc0a01048747a00700104220801024160d70007890010482c7a00700124040500824ae0070003c10020095c1a007000200a010491032007000200405009d81600700020040500824ea00700020040500938e800700104220801014163e7000080a16048747a0070002004160482c1a00700044ba0801014020970003810021180412007001cc4a020280412007000200a0104874e4007
  | 7, 0, 7 => 0x44100211804121d700094100202804fa0070003c100202804d400700044100202980120b70002004012b8f81a0070009410030100412007000444a0801004120d700008be012f02c7a00700020f8050082416007000203c7b0082416007000444a0801014023e700020047a02804120070002004333c80412007000441002028041258700020040104874f00070004410020301402097
  | 7, 0, 8 => 0x44100202858120b7000200405009a87c0070010404050482c7a007000200a01048f032007000200a014102d0a0070002004050087cae0070002004014202c1a007000080a01049547a007000200a01048e43200700094108302805040070003c1002028050200700020040500825007f7000441002198041262700020fc050082416007000440a010482c323d70012404010482c00427
  | 7, 0, 9 => 0x23c108e0280416007000211a0500824160070002004050082d1800700044108b01004120b70002026050482c3200700021140202804120070012404010482c1a007000441e080101402577000200401049a81a00700020040104a241a00700094100202804ca8870003c1002028048e7f70012404050082c7c007000941002028050e0070002004050095c200070021810023c80412007
  | 7, 0, 10 => 0x3c1002028049c00700094107c02804120070002004010f82c1a007000200a01058c8320070009810020280416007000200492028241600700044100200824ae0d7000203c02008249c0070002004050082d228870002004010491c1a7f7000080a01049107a00700044100202804ae3e700020044327804120b7000209e010482c3200700020ee0602804120070024010020280416007
  | 7, 0, 11 => 0x25c10020280416007000203c48009181600700044920202804120b700044100217814120b70002004050087d2c007000080a01048e47a007000441e0801004160d7002541002028041200700020040500824a0007000206a05008243a34700044100202804126a70001402090e8647a00700020040500825280070002004010583420007000200405008e49a0070002004050082526007
  | 7, 0, 12 => 0x206a2002804120b700104220801014121d7000200405008253a0070004410020082c7c0d7000200401049381a0070002004010482cb2007000200405008253800700020040500a6c16007000200c050082400347002681002028041200704008140602804120080002106060280412007000200405009387c007000080a01048f07a00700094107e02804120070002132010482d30007
  | 7, 0, 13 => 0x941002218041242700174100500824320070002004050082d4a0070002106014102c1a00700044100202804161070029010020280412007000441002028043e0b700094100211804120070002004013e82c1a0070002004050082d460070002004a20282416007000200405008254200700020040500825400070002004010482d3e007000941002028053c0070000826050482c7a007
  | 7, 0, 14 => 0x941005008f832007001b804050082c200070002004015682d580070002004050082450007002ac10020280412007000200a010496032007000200c050082432007002a810a902804120b70002004013282c1a887002a0100500824320070002004014382c1a007000941002028048c007000080a01058c87a0070029c101e008241600700298040500824160070003c1c020280416007
  | 7, 0, 15 => 0x203c4800824aa00700044105c01014120b70002004055982416007000200a600482c32007000941001048343200700021060500ac8160070002004055882416007001240405008243a00700020040500825600070003c1002008741a007000200401049281600700020047a2780412007002bc100221804120b7000945402028041200700044100202804124e70002004050082d5c007
  | 7, 1, 0 => 0x3c1005008e432007000206e020282416007000200a160482c32007000200602030041200700044108302805040b700020040104ad81a0070002004011f9141a007000203cb500824160070002004010e8f81a007000b81002028048a007000206601049883200700044100202804fa0b7000200405301941600700095680202804120070002046010487432007000206a050087c16347
  | 7, 1, 1 => 0x200a0104874320070002004050087420007000381002008241a007001042208028241619700020044300824ae4270003c10050095c320070002004050087c3a0070009410022f804bc007000441002028050e0b70002004b902804160070003c100202804ac007000381002028047c00700020040104ae01a0070002004055b82416007000200405009ac1600700094101e2400412007
  | 7, 1, 2 => 0x2fc10020280416be7000200c052400412007000206a05009f416347000200a012b8f8320070003c108d02804160070002002091c83432007000444a0802804121970002004012f02d7a0070002004bc00824160070003c10021180416007000203cbb0082416007000441e0801014021d700020040500824720070002004050b0248e007000200a0104ae832007000200a011c8f832007
  | 7, 1, 3 => 0x2004430082c7c427000084601048747a0070002004050082584007000441002008243a0d7000080a600482c7a0070003c100249014160070004410020280412b67000441002028047e4570003c10020280582007000441002028043a3e70002180020280412007001044a0801014120070002002092b834320070003c10022180416427000080a01049607a007000200401049581a007
  | 7, 1, 4 => 0x80a010482d940070002004012302c1a00700020040564824160070032010020280412007000218e020280416007000200405008258c007000441c08010140209700021060202804ac007001240a010482c320070003c10010583432007000203c4800824ae0070002090010482d8a0070031010020280412c37000d40a010482c7a347000086601049887a007000200a01049a832007
  | 7, 1, 5 => 0x441002028041256700104220202824163d7000200a01048e59e0070002004010482cf0007000200a010491c327f700020040104834980070002004010482d9ccd700020020b1f0343200700094103701014120070003c1002028583a0070004410050082472197000203c13240241600700020040500b3016007000200405008f898007000200a0104b2c32007000080a160482c7a007
  | 7, 1, 6 => 0x2004d5008241600700044100202805a80b7000203c480082c7c007000200a010586420007000200416048741a00700044100211804120b70002004d3028041600700104100202824ae007000080a012b8f87a007000200a010f82c32007001740405008249800700348100268804120b700020040500825a00070003c1077028043a0070003c101e240041600700044100500824ae197
  | 7, 1, 7 => 0x1041e0801014160070009410020981412007000441002028048c0b70003c100202804aa007000001e0e01014020060003810020285812007000200405008242a00700020040500825b400700039b202028041200700020ee01048741a007000441e08028041619700020040500825b00070035c04050082416007000b8100202805ac0070002004050b024de0070000802092b8347a007
  | 7, 1, 8 => 0x8020b1f0347a00700378103502804120b7002a0100202804120070002004050099416be7000200a013e82c32007000200401049541a007000200405009acae0070010410020282c7c0070004410010482c1a1970002004056e8241600700044100202804124c70002004dc02804120070004410050082c7c197000080a01049a87a007000200a01049383200700020040500b6c16007
  | 7, 1, 9 => 0x20045f710041600700044107702804121d700044101e24004120b7000200a0105934320070038c100271004160070002004e1008241600700094100202805c0007001b810020082c1a00700044040500824ae3d700044100202858121d70003c100202804880070009410020280464007000080a010491c7a7f700020040500b7c1600700021068e02804160070010410020482c1a007
  | 7, 1, 10 => 0x3c10020280472007000217605008243a00700020041302824ae007000200443008243a4270003c100500874320070002004e80282416007000200401049101a00700020046300824160070039c100202805cc0b70003c1c0202804120070004410022f804bc0b70002004057282416007000080a010f82c7a007000200a013282c328870002004e40082416007000200a014382c32007
  | 7, 1, 11 => 0x200405008e47c007000200a0104ad83200700021160200824160070002004010482dd8007000200a011f914320070004404050082c7c3d7000200a010e8f83200700020044f00824ae007000080a01049387a00700044100202bac120b70004410020280412557000203c0209824160070003c100202804780070003c10025e00416007000200a010482dd43470002004050482c00e97
  | 7, 1, 12 => 0x20c0a014102c7a007000381005008243200779020040500824160080002004f10280412007000200401048f01a0070003de0020280416007000080a013e82c7a00700020040104989de007000200401048e41a0070003ddc0202804160070003c100209814160070004404010482c1a3d70002002090e8343200700044dc0801014020b70002004050082574007003b410060280412007
  | 7, 1, 13 => 0x941002708041200700020044f0082c7c00700020040500825ec007000080a013282c7a887000080a014382c7a0070002004130482c1a007001240405009181600700020040500b087c007000200a01048e43a007000203c48008243a0070004410020280412f5700020040500a1016007000200405008248ec3700044100202804124470002004130282c7c00700020040104bd1e6007
  | 7, 1, 14 => 0x20040500824d40070009410020298012007000200a010482df4f9700020040500825f0007000200a01049583200700020040500825ee007
  | 8, 0, 0 => 0x200405008248e7f7000200401058f81a0070401402090595c32008040080209059141a008078200405008fc160087e8200405008243a008040080a010482c00c3804009f8050082416008040080a010482d0a00807820040500824ae008040086605008248a0080401402091c82c3200812820040500824003480101402092f02c7a008043ec040500824160081282106020280412008
  | 8, 0, 1 => 0x4008023f0482c1a0087382004050082416008040080a010482dd40080117c0a010482c7a0081702004050082416008040080a010491cae0080002004050087c16007040140209058659e00808820040500824161d8010140209058f4008880420c040500a0816008040080a0104ac8160080004410020280412577010140209058347a00812820040500825ac008041dc040500824ae008
  | 8, 0, 2 => 0x40080a0132824ac008040cc0a010482c32008088200405008243a008040080a010482c010081282004050082432008040080a010482c00ff8000441e0801014020b70782004050082c7c00807820ee02028041600808b64100202804120b8040080a010482d0000808820040500825040b80420c04050082c8a00804008860500824ae008043f8040500824160080002004050082c20007
  | 8, 0, 3 => 0x41dc04010482c1a008040080ad100824160080400886010482c00428078200443028041600800044100202804163e7040080a010495c010180882004050082416458040080a010495c00348000200405008249c007041dc04050082c7c0080420c040500824ae0080782004050091c16008040080a010482c004b8040080a010482c98008040080a010482df40080782004010482c1a008
  | 8, 0, 4 => 0x88200405008fc120b80782004050082c003480400802092382c1a00807821060202804160081282004050082400c380101402090595c7a0080400886050082c7c008000200405009f4160070407804050091816008040080a010482d9c008040080a012382c7c008040086605008248e008040080a012382c64008538200405008241600800044100200824160d7040080209058f81a008
  | 8, 0, 5 => 0x128206a02028041200800020040500a1c160070400a0c0500824160080782004050082c00be80441404050082416008040080a010482c0104855044100202804120b8040080a010482c200080440c04050082416008040080a01810241600815020040500824160087e8200a010482c32008042640a010482c320080400886010482c1a008040080a010f8241600800021060500a0816007
  | 8, 0, 6 => 0x4008660500a1c160080882004a902804120b817094100202804120086c8200405008243a0080400802090583400348040080a010495c32008040096a0500824160080420c04010482c1a008040080a4f00824160085a020040500824160080883c100202804120b8040080a01058f800348838200405008241600800020040500994168870420c04050082c7c008040080a01048e432008
  | 8, 0, 7 => 0x1282004050082498008088200405008248e0b8000200405008747c0070400a10050082416008040080a010482c00648040080a010482c6c00812820040500824c4008010cc0a010482c7a00808820040500824163e812820040500824007f8128200405240041200808820ee0202804120b8000941005008243200733844100202804120b8040d4040500824880080003c1002028043a007
  | 8, 0, 8 => 0x5f83c1002028041600804078040500824aa008040080a01058f832008040080a010482c010c87182004050082416008040080b0b0082416008040080a010482e14008040080a01058fa12008000200401048741a007040097605008241600808820044302804120b8040080a010482c00cd8088200a010482c32008000200405008256c0070782004050082c32008000200405008fc8a007
  | 8, 0, 9 => 0x200a010495c3200788020040500824160080420c040500824b000800020040500824ac007078200405008243a008128203c020280412008000200a01048e432007040080209058343200869020040500824160080882004050082416348040d4040500824ae008040080a010482e1e00808821060202804120b8044380405008241600886820040500824160080003810020280412007
  | 8, 0, 10 => 0x7e8200405008256c008040080b110082416008000200423008241600700044100202804121d7040082605240241600804008020905835e60081282004050082400428040080a01048e416008041dc0405008243a00804078044800824160080400802ad0482c1a008078206a0202804160080401402520482c3200812820040500994120080401402090587432008040080a4800824ae008
  | 8, 0, 11 => 0x2004050091816007088080a010482c7a008040080a010482d220080782004050082c007f80782004052400416008040080a010491c3a0080002004430082416427040d404050082c7c0080003c10050082c320076c820044302804120b86c8200a010482c320080401402094102c320081703c1002028041600812820040500824bc008040091c050082416008040080a010482c01128
  | 8, 0, 12 => 0x40084605008243a0080002004050082498007040080a480082c7c008000200a01058f832007128200405008240088804014020905914320084782004050082416008128200405008241a0087e8203c0500824160080400a2605008241600876820040500824160080882004050082416198040d404010482c1a00857820040500824160080782004050082cc4008040088605008243a008
  | 8, 0, 13 => 0x2004050b0243a0070401402090586530008040080209059881a008040080a010482c6000804078040500824ae00804008020905834007f8040080a010487400348040080a010482d8a0080400890010482c1a00812820045f02804120080420c0405008243a008040080a0104c54160080002002090583432007040c40405008241600804008660500824c40080400a28050082416008
  | 8, 0, 14 => 0x782004050082c20008040080a0104c58160080407804010482c00428078203c020280416008040084005008241600800020ee05008243a007000203c480082416007010140209058747a0087802004050082416008040080a010495c00428000080a010495c7a00777020040500824160080782004050082c5a008040080a010482d7a00804014023f0482c32008040080a0132824ae008
  | 8, 0, 15 => 0x41dc0a010482c3200843020040500824160080782004050082c0042808820040500825cc0b88b8203c02008241600804008020905b381a00807820040500994160080101402094102c7a008040080a010482c011a80400a32050082416008040080a010482c01188040080a79008241600800020045f00978160078b820040500824ae008088206a0202804120b8078200a010482c32008
  | 8, 1, 0 => 0x2002004050082416008040080a013282c7c0080407804010482c1a00800020040500824aa00708820040500824167f8040080a010487432008078200405009781600808820040524004120b8040080a010482dde00804009320500824160080004410050082416197040140209058f83200812820040500824ae00873844100202804120b8040080a010495c1a0080407804050082c7c008
  | 8, 1, 1 => 0x70200405008243a008000080209058347a007001b8100202804160070410c0a010482c320080400802650482c1a008040080b1b0082416008040080a01058f800428768941002028041200804014020905864a20080401402092382c320080010410020282416007000080a01058f87a007040080a01049bc3a00804008be0500824ae008010140209059147a0080882004050082416628
  | 8, 1, 2 => 0x420c0a010482c3200807820045f028041600801014023f0482c7a0088b82004010482c1a008040080a010f82c003487183c1002028041600808820040568804120b88f020040500824160080400802092f02c1a00862020040500824160080782004050082c0088804474040500824160088b82004050082c7c00804008020905834004280782004050082c1a0080400a38050082416008
  | 8, 1, 3 => 0x4008be050082c7c0080400802090583400888040d40405008243a0080400802090583400cd81282004010482c1a0080448004050082416008040080a010482e3e008040080a010482ce40080420c040500994160086c8206a0202804120b81282004050082c7c00800020040500824880071282004330280412008040080a01058f81a0080401402090586400348040080c050082416008
  | 8, 1, 4 => 0x40080a48008243a00800044040500824163d70400a4a050082416008000200a010487432007010140209058f87a0083b8080a010482c7a00808820040500994120b81282004053c8041200883844100202804120b8920200405008241600804008be010482c1a0089182004050082416008040080a010482e44008040080a0104bd016008088203c0202804120b8040080a019082416008
  | 8, 1, 5 => 0x40d40a010482c003480110c0a010482c7a0080400a500500824160080782004050082cae00808c5c100202804120b80101402092382c7a00807820048e028041600800020040500824780070400a4e05008241600808820040500824bc0b8044980405008241600843094100202804120080401402090586400f9800020040500824720070882004050082416428040080ae20082416008
  | 8, 1, 6 => 0x40780433008241600800020044f0082416007040080a010482e58008418080a010482c7a0086209410020280412008958200a010482c320084783c100202804160080882004050082416888088200405008241666804008660500824ae00808894100202804120b808820040500824160d80002004130282416007040080a0104ca816008040080a010482e52008040080a012902416008
  | 8, 1, 7 => 0x40080a010482e60008040080a010482cd4008040080b2f0082416008088941002028041200807820043302804160080002004050082c64007040780405008243a00869044100202804120b81282004060280412008040080a010482e5c008208441002028241600808820045f02804120b8044b4040500824160080400802090595c1a008040080a010482cd8008010140209058f400348
  | 8, 1, 8 => 0x10140209058647a00804014020905864007f80401490010482c320088b8200405008243a0080400866010482c1a008044c4040500824160080400802090583460008040080a010482ca8008040080a010482d300080400866050082c7c008040080a0104874004287e820040500824ae008040c404010482c1a008040d40a010482c32008000080a01048747a007040080a01328243a008
  | 8, 1, 9 => 0x4008be05008243a008040080a010491c007f83382004050082416008040d40405009f416008040095205008241600804014020905be8320080f12404050082416008128200405008243a008040080a01048741a008040080a01058f80118899820040500824160080401402090598832008044c804050082416008040d40405008241634855020040500824160080882004050082416578
  | 8, 1, 10 => 0x40780a010482c320080883c100202804160081a8080a010482c7a008000941002028047c007128200405008248a00800020040500824b0007000200406028041200708820043302804120b8040080a010493816008040080a010495e440086f020040500824160087e82004010482c1a008001741002028041200708820040500824ae00812820040500825040087e82004050082c7c008
  | 8, 1, 11 => 0x10140209058f4007f804008860500824164280882004050082c7c0080401402090586400428040080a010482c01018000206a05008241634700020043300824c40070101490010482c7a008000140209058647a007000200423008243a0070401402650482c320080400802090583558008040084605008241600800020040530024160073982004050082416008000941002008241a007
  | 8, 1, 12 => 0x400a680500824160089182004010482c1a0080003c100202804ae0070400802097a02c1a0086c820040500824ae008040080a01329781600808bf4100202804120b88b8200a010482c320080002004050b02416007040080a010482c00be80882004010482c1a008010140209059887a00807820040571004160080401402092f02c32008040080a7b0082416008128200405008fc12008
  | 8, 1, 13 => 0x7820040500a08160086c820044f00824160080417c0a010482c32008040080a013282c008880002004050095c7c007040080a010482e12008000444a080101402097128200405008247c00812820ee020280412008040080a010482c00f980401402090586400888128200a010482c3200804014020905834320080782004050082c3a00800104220801014120b7040080a010493800428
  | 8, 1, 14 => 0x782004050082c8a00895820040500824160086c82004050082c7c00804008be050097816008040080b360082416008040080a010482cde00812820044302804120080f0080a010482c7a008040080209058741a008040780a480082416008044d404050082416008128200405008248e008040080a01058fa520080002004010495c1a007040086605008243a008040080a010495cd4008
  | 8, 1, 15 => 0x3c10020082c1a007040080a015682416008010140209058f4004286c82004010482c1a008040080a0104cdc1600800020040500824d40070400802094102c1a0085f8200405008241600807020040500824160080101402650482c7a008
  | 9, 0, 0 => 0x40080a010482cae00804008be050082416008040080a010482c008881282004050082416008040080a010482c1a0088b82004050082416008040080a010497816008040080a010482c00428000080a010482c7a007040080a0132824160080407804050082416008040080a010482cc4008040080a010482c007f8040080a480082416008000200a010482c32007040d404050082416008
  | 9, 0, 1 => 0x40080a010482c7c008041dc040500824160080782004050082416008040080a011f824160080002004010482c1a0070002004050082c7c007040080a010482c8a0080003c100202804160076c82004050082416008040080a0104a0816008040080a010482c3a00800020040500824ae007088200405008241600800094100202804120077e820040500824160080400866050082416008
  | 9, 0, 2 => 0x40080a010482c32008000200405008243a007040080a010482c003480420c040500824160080400886050082416008040080a010491c1600800044100202804120b7
  | 10, 0, 0 => 0x2004050082416007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 49
  | 5 => 58
  | 6 => 67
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
  | 0, 0 => 0xfc0f000f8000000000000000000000000000000001c1c1c380000000000ff0000000ffff0003fffc0ffff000f8fffff000000000000000000ff0000000ffff1c3bfffc0000ff000000000fffffffc00000000000000fff00ff00ff03fe03efffffffff000000000000000000
  | 0, 1 => 0xffff000f8fffffe0e0e0c3e1f39fff000000fffff1c1c1c3800000fffff00fffffff0000fffc0003f03f0f000703f0fe0e01f3fe1f06e3800f0e6e38cc1c1c1c3b99cb5fffffffff000001c1c1c3800000fc0f000f8fc0f0e0e0e0c3e1f39fff000000fffff0000000000000
  | 0, 2 => 0xfffff00ff00000ffff0003fffc0000000000fff00ff1cff3bfe03e000ffffff00000e3e3e3c7fffff000ff0000fffff00000003fffff000000000fff00ffffff03fe03e1c7fff0191c7331c1ce3c799c8a000000000ffffffffffffffffff0000fff07000001f1f1f3c1e0c6
  | 0, 3 => 0xfc0ff00f8fc0f0e0e0e0c3e1f39000ffff0000000fffffffffffc0000000000000001c1c1c3800000fff00f0e6fffff1c1c1c3800000e3800f0e61c733e3e3e3c46634a03ff0ff0703f0fe0e0e0c01e0c6fff00fffffffff00000003fffff00000ff00000001c1c1c3800000
  | 0, 4 => 0xffff00000000000fffffffc0ffff000f8fffffe0e0e0c000000fff00f0e6fffff1c1c1c3b99cb500000ff00fffff0000fffc0003f00000ff0000000ffff1c3bfffc0fc0f000f803f0f1f1f1f3c1e0c6000000000000001c1c1c3800000000ff0000000000000000000000
  | 0, 5 => 0xfff00ffffff03ffffeffff0f0feffffffcfcfcfbf9fbde380000e0e38cc0000000381c311c7000f191c7331c1c1c386634afff00ffff00000fffffffc00000fffff0000fffff0000000000000fff0000fffffffffff00000003f000000000000001c1c1c3800000
  | 0, 6 => 0xfff00ff1cff3bfe03e00000ff00000001c1c000399c80fffffffff00000fffffffc00000000ff0000000000000000000000e3800ffe6e38ccffff1c3bffff5fc0f000f8e00c00000000381c31fffff00ffffffffffffffc0003f000ff0000000000000fffc00000
  | 0, 7 => 0xff8f0f0feff8fcfcfcfcfbf9fbd03f0fff0703f0f1f1f1f3c1e0c6000ffffff00000fffffffffffffffffffffffffffe3e3e3c7ffffffffff00f8fc0f0e0e0e0c3e1f3903f0fff070380c1c1c1c3818084fff00fffffffff1c1c1c3bffffffffffffff000ff000000fc01fc1
  | 0, 8 => 0xfffffffffe38cc1c1c1c3b99cb5000f0000000000e0e0e0c3e1f00e000000e0e00c00000000381c31e3800f0e6000001c1c1c3800000fffffffff00000ffff0003fffc000000ff00000000000000000000000000000fffffffffffffffffffff0000e0fffff0000000381c31
  | 0, 9 => 0xff00000000000000000000e3800ffe6e38cc1c1c1c3b99cb5fc00000f8fc0f000000003e1f39000ff0f1900000e3e3e3c46634ae3800ffe6000000000000000000fffff00fffffff1c1cfffc0003f00000000000000000000000000000000000000000ffff000000000
  | 0, 10 => 0x1c7ff0f191c733e3e3e3c46634ae3800f0e6e00c00000000381c3100000f000000001c1c1c3b99c80ffffffffffffff0000ffffffffffc0ff00f8fc0f0e0e0e0c3e1f39ffff0fffffffffe0e0e0c3ffffffc00000f8fc0f000000003e1f39e3800ffe6e38cc1c1c1c3bffff5
  | 0, 11 => 0xfc0f0fff8fc0f0ffffe0c3ffff900000000000000e0e00003e1f00fffff0f19fffffe3e3e3c46634a000000000fff00fffffffffe03e000000000fff00ffffff03fe03effffffffffffffe3e3e3c7fffff00000ff000000000000003fffc0e000000e0e00c01c1c1c3b81c31
  | 0, 12 => 0xe3800f0e6ffffffffffffffffff000000000e38cc1c1c1c3b99cb5ffffffffffc0f0e0e0e0c3e1f39fc0ff00f800000000000000000000000000000000ffff0003e1f0000000f000000001c1c000399c801c0ff00181c030e3e3e3c460308000000000fff00ffe0ff03fff3e
  | 0, 13 => 0xfffffffff000001c1c1c3800000fff0fff07fffff1f1f1f3c1e0c6000000000fff00ffffff03fe03e000000000fffff0000fffc0003ffc0ff00f8fc0f0e3e3e3c7e1f39000ff000000000e3e3e3c400000fffff00f8fffffe0e0e0c3e1f39ffff000f8e38cc0000000381c31
  | 0, 14 => 0xe38fff0e6e38ccffffffff99cb5fc0f000f8fffffe0e0e0c3fffff1c7ff00191c733e3e3e3c46634ae000000e0e00c00000000381c31ffff00000fffffe0e0e0c0000001c7000f191c733000000006634affff000f8fffff0000000381c31000000000fffccff1cff3bffcbf
  | 0, 15 => 0xe3800f0e6000000000000000000000ff0000000001c1c1c3800000fc0f000f800000e0e0e0c00000000000000000000ffff1c380000000000000000000ffff000000000e3800ffe6e38cc1c1c1c3b99cb500000f000000001c1c000399c80fffff00fffffff0000e3c40003f
  | 1, 0 => 0xe000000e0e00c0e0e00003e1f31fff00ffe6fffffffff1c3bffff503f00ff0703f0f000000001e0c6fffff00fffc0f0e0e0e0c3e1f39fc0ff00f8fc0f0ffffffffe1f39000f0000000000e0e0e0c000000e380000e0e38cc1c1c1c3b81c310000000001c733e3e3e3c46634a
  | 1, 1 => 0xfffff00f8fffffffffffffe1f39000f0000000000e0e0e0c000000000ff000000000e0e0e0c0000000000fff00000001f1f1f3c1e0c000000ff0000000fffffffffffc000000f000000001c1c1c3b99c80e380000e6e38cc1c1c1c3800035fc0f000f8000000000000000000
  | 1, 2 => 0xffff00000fffffe0e0e0c3e1f00e000000e0e00c00000000381c31fff00f0e6fffff0000000381c311c7ff0f191c030e0e0e0c060308fff00ffe6e38cc1c1c1c3b99cb5000000000fff00ffe0ff03fff3e00000000003f0f1f1f1f3c1e0c6fff0000e0fffffe0e00003e1f31
  | 1, 3 => 0xfffff00fffffffffffffffffffffc0f000f8fc0f00000000381c31fff00f0fffffff1c1c1c3b99cbfe3800f0e6fffff1c1c1c3bfffffffff000fffffffe0e0e0c3e1f3ffff00f000fffff1c1c1c3b99c80fff00fffffffffffff0003fffff00000ff000000000000003fffc0
  | 1, 4 => 0xfff000000fffffffff000000000fff0000fffffff000000000003f03f00ff0703f0f1f1f1f3c1e0c6fff00ffe6fffff1c1c1c3b99cb503f0fff07000001f1f1f3c00000000000000fff00ffffff03fff3efff00f0e6fc0f00000000381c311c7ff00001c733e3e3e3c400000
  | 1, 5 => 0xfffff00ffffffffffffffffffff03800ff060380c1f1f1c381e0c4fffff00fffffffe0e0ffffe1f3ffc0f000f8fc0f00000e0c000039fff0000e0fffff1c1c1c3b81c31000ff0000ffffffffffffffffff00000000000000fffffffc00000fff00fffffffff1c1c1c3bfffff
  | 1, 6 => 0xfff33ffe3ffc7fe37ee38000000e38cc1c1c1c380000000000000000000ffff1c3800000ffff000f8fffff0000000000000000000000fff0fff1fff3ffe0fe000ff000000000e0e0e0c000000000000000fffffff00fffffe03fe3800f0e6e38cc1c1c1c3b99cb5
  | 1, 7 => 0xffffffffffffffe0e0e0c3e1f39ffff000f800000000000000000003f0f000703f0f00001f3c0000600000ff0000000e0e00003e1f0000000000000000ffff000000000fff00ffffe38cc1c1c1c3b99cb5e380000e0e38cce0e00003e1f31e380000e6e38cc00001c3b81c35
  | 1, 8 => 0xf0000000000e0e0e0c3e1f00000ff000000000e3e3e3c400000fff0000fffffff000000000003fffffffffffffff1c1c1c3b99cb5fff00f0e6000000000000000000e3800ffe6e38cc1f1f1c3b9fcf5e3800f0e6e38cc0000000381c31fc00000e0fc0f01c1c1c3b81c31
  | 1, 9 => 0xe3800f0e6e38cc0000000399cb5ffffffffffffff0000fffc0003ffffff00ff000000000000000000fc0f000f8fc7f3e3e3e3c7e7f7bff800f0feff8fc1c1c1c3bf9fbd000ffff0000000fffffffffffc0000000000fff00ff00ff03fe03efffff0000fffffe3e3e3c400000
  | 1, 10 => 0xfff000000fffff0000000000000fc00000e0fc0f00000000381c3100000ff0000000fffffffffffff000000000fc0f0e0e0e0c3e1f39ffff000f800000e0e0e0c00000000000ff00ffffffffffffffffff00000000000000ffff0003fffc000000ff00000001c1c1c3800000
  | 1, 11 => 0xfc7ff00f9fc7f3e0e0e3c7e1f3bfff00ffffffffffffffffffffff000000000fff00ffffffffffffffff00f0e6000001c1c1c3800000fc0f000f8fc0f0e0e0e0c3e1f39e3800ffffe38cc1c1c1c3bfffffffffffffffffff0000000000000e3800f0e6e3fcf1f1f1f3f9fcf7
  | 1, 12 => 0xfc0f000f8ffffffffffffffffff000000000fc0f0e0e0e0c3e1f39000000000fffffff00ff03fffff00000ff0000000ffff000000000ffff0fff8fffffffffe0c3ffff900000000000000e0e00003e1f0000000ff00000001c1c000399c80fc00000e0fc0f0e0e00003e1f31
  | 1, 13 => 0x1c7ff00191c7330000e3c40000afff00ff00fffff0000000000000ffffff0e6fffffffffffff99cb5fffff00fffffff0000000000000000000000ffff0ffe0ffc3fff3f000000000fffff00000003fffff000000000000000000000000000000000000fff00ffffff3bfe03e
  | 1, 14 => 0x1c7ff0f1900000e3e3e3c400000000ff0f0000000e3e3e3c466340000000000e38cc1c1c1c3b99cb5ffffff0fffffff1c1cffff99cbfe380000e6e38cc00001c3800035fffff00f8fffff0000000000000000ff000000000e3e3e3c400000fff00f0e6fffff0000000000000
  | 1, 15 => 0xfc0f0fff8000000000000000000fc0fffff8fc0f0ffffffffffff9fffff0000ffffffffffffc00000e3800f0e6e38ccffff1c3b99cb5000fff00000000ffffffff99c80ffffffffffffff00000003ffffffff00ffff000000000000000000e3f00ffe7e3fcf1c1c1c3b9fcf7
  | 2, 0 => 0xfff000000fffffffffffffffffffc0f000f8fc0f0ffffe0c3e1f39e38ffffe6e38ccffffffffffff5000000000000000000000000000fffffffffe38ccffffffff99cb5fffffffffff8fcfcfcfcfbf9fbd1c7ff0f19000000000000000000fffff0000000000000000000000
  | 2, 1 => 0xffff0000000000003ffffffc0ff00f800000fffffffc00000fff00f000fffff1c1c000399c80e38fff0e6000000000000000000000ff000000000ffff00000000000000000000000fffffffffffff0000f0000000001f1f1f3c00000ff8f0fffeff8fcfffffcfbffffd
  | 2, 2 => 0xfff00ff00fffffffff0003fffc0fffffffff00000e0e0e0c00000000000ff0000000e0e00003e1f00e0000ffe0e00c0ffff0003ffff1000ffff0000000ffff0003fffc0fff00ff00000000000000000000fffffffff00000ffff000000000ffffffffffffffffff0003fffc0
  | 2, 3 => 0xff00ff000000000fffc0003ffff000000fffffe0e00003e1f00ffffffffffc0f0ffffffffe1f39fc0f0fff800000ffff0003fffc000000f00000000ffff000399c80000ffff00000000000000000000fffffffffe38ccffff1c3bffff503f0fff07000000000000000000
  | 2, 4 => 0xe3800ffe600000ffff0003fffc0e38fff0e600000fffffffc00000ffffffffffc0f0ffffe0c3ffff9fffffff00ffffffffffffffffc0fffff00fffffff0000fffc0003f000000f0000000e3e3000066340fc0f0fff8fc0f0e0e0e0c3e1f39000ffff0000000fffffffc00000
  | 2, 5 => 0xff0000000ffff000000000fffffffff000001c1c000399c80e00ff00e0e00c0ffffffff81c31fffffffffe00c00000000381c31fff00fffffffff00000003ffffffffffffff00000e0e00003e1f0000000ff00000001f1f00001e0c0000f0ff0000000ffffe0c3fffc0
  | 2, 6 => 0xe38fff0e6e38cc1c1c1c3b99cb500000000000000ffff0003e1f00fffffffff00000fffffffffffc0000f0000000000ffffe0c000000fffffffffffffffffffffc00000ff8fff0feff8fcfffffffff9fbd000ff000000000ffffffffe1f00000ff0000000001c1c1c3800000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc0f011f8d80a0e4e4e4cac1639924994084492aa7d7d7dfc8041149244ff5024955ffff0003fffc0ffff899f8fffffedededdfebff9db6ddffd46dbffffff7dfffffd1924ff4484492aafffffffc8041124922222bfff00ff00ff03fe03efffffffff92400929292225522e
  | 0, 1 => 0xffff899f8fffffedededdfebff9fff99c884fffff7d7d7dfdaadd1b6dbb00afdb6aa0000fffc0003f4ad4b11572765ae4e41b37e1f06e3811f0e6e38cc3c3c3c7b99cb5fffffffffdb6aafffffffed563ffc0f011f8fc0f0e4e4e4cbe1f39fff888800fffff494949952a9c0
  | 0, 2 => 0xb6dbb00afb6d556d6d9221aadeea693362affff88ff3cff7bfe43f00066377b00000828282025522e924ff448424955929292212a9c024966662bfff00ffffff03fe43e555aaf04938e663c3cc38799c8a0000000006dbff6d6d6dddaadd1000076607000001212122014006
  | 0, 3 => 0xfe4ff55fcfc0f0f6f6f6ebe1f39db6ffffd46dbfffffffffffffd1820114084410883c3c3c7880411fff99f8e6fffff7d7d7dffbbdf5e3811f0e68e333515151a63316491bf0aa834ada5e4e4e4c89e4d76db00bb7bb6d55000000037fbeecb255ffd4659ddffff3c7bfffd1
  | 0, 4 => 0xdb6bbbbd46dbff0000ffff7fbd1ffff899f8fffffedededdfebff9fff99f8e6fffff7d7d7dffbbdf549244ff50492aa92926dde55211cb255ffd4659ddffff3c7bfffd1fc0f011f891b0f898989164b2e8924dd4484492aaffff7dfc80411924ff4484492aadbdbdbb400000
  | 0, 5 => 0x24922222bfff55ff6dff03fedfeffff9f9feffffffdfdfdfffbffde381090e0e38cc2c2c2c5b89cb18e3114b9d555993c3c3c78e675b6db00bb7bdb6aa6d6d6dded563ffffffcc84fffffdbdbdbb52a9c024944442b92400ffff00008042e82055448441088bebe3c7880411
  | 0, 6 => 0xb6dbb62affffaaff7dfffffe43f49244ff5020844bebe0003dde80fffffffffdb6aafffffffed563f924ff4484000009292922000000eba55fff6e79ddffff3c7bffff5fc0f011f8f00c0a4a4a44bc1e39b6dff44afdb6aafffffffc8043f924bb0084492aa0000fffc00011
  | 0, 7 => 0xff8f1f1feff8fcfcfcfcfbf9fbd03f0fee0703f0f1b1b1b341e0c60007777ff00000b6b6b66ad563f7dfeebf7bbef77c3c3c3877fbeefffffddfcfe4f0f6f6f6ebe1f3903f0fee0703c0c1a1a1a301c086efb11fbfff7ddd3c3c3c7bfffffdb69999d4000ff000000fc01bc1
  | 0, 8 => 0xffffffffff3cccbebebe7bddebfd80f011d06c0f0e4e4e4cbe1f11e001010e0e00c02424244b81c31e3811f0e6c30883c3c3c7a91435fffffffffb6d55ffff9223fffee49244ff5000000929200025520024922222bfffffff6dffdffedfffff9898e0fffff6d6d6ddfabdf1
  | 0, 9 => 0x49244ff5024955dbdb00037fbc0eba55fff6e38ccbebe3c7bddeb5ec01011f8f40d02424244be1f3900066071900000828282004420aeba55fff6820009292102255224b6dbb40afdb6aa3c3cfffc8043fdb68888006dbff494949952a9c000044440000000ffff000080400
  | 0, 10 => 0x1c7ee0f191c733c3c3c3846634ae3811f0e6e20c03434346b91c35c3011f0c4618cc3c3c3c7b99c91fffbbbbfffffff0000ffff7fbfffe4ff55fcfd2faffffffffe1f39fdbf0bbfbfedf5e4e4e4cbfffff6c0001178b40500000000361b28eba11fbf6e79dd3c3c3c7bffff5
  | 0, 11 => 0xfd2f4fff8fc9f5ffffe4cbffff948040115024050e4e40003e1f00fffee8f19fffffcbcbcb956ebca24922222bfffaaff6dffdffe43fb6dee662bfffaaffffff97fe43e6db66bf7bb6d55828282037fbee49244ff5024955929200037fbc0e201150e4e10c83c3c3c7b81c31
  | 0, 12 => 0xe3811f0e6efbff7d7d7dffbbdf5000000000618cc2c2c2c5988c91ffffffffffe4f0f6f6f6ebf5f3ffe4ff55fc90000929292224122849244dd5024955ffff0003ebfc041000f040208443c3c000399c801c4ee05181c232c3c3c384603086c962337bfff50ffe4ff03fff3e
  | 0, 13 => 0xfffffffffd3488bebebe7ad563ffff8fee07fffff5b5b5bb53e9c66db66ee2bfff55ffffff03fedfe000000000492aa00006ddc00011fc4fe15f8fc2f2e7e7e7cfe1f39104ee040008222c3c3c38400000fffffddfcfffffffffffffebff9ffff899f8f3cccacacac5bc9eb9
  | 0, 14 => 0xf3cfff4e6ebaeeffffffff99cb5fc0f011f8fc9f5e4e4e4cbebff9145aa00091c7334141c3842214ae805011f0e00c0a4a4244bc1e31ffff88880fffffedededddaadd10c3000b1914511000000006634affff899f8fffffedededdfebff924922222bfffccff2cff5bfecbf
  | 0, 15 => 0xe3811f0e6820001010102211024924ff4484492aafffffffc80411fc0f011f8d80a0e4e4e4cac1639924dd4484492aaffff7dfc8041149244cc0024955ffff0001aadc0eba55fff6e79ddffff3c7bffff549200f840249557d7d0003bbdc034daa002b9a6220000c3840002e
  | 1, 0 => 0xe805011f0e40d0e4e4244be1f31fffddfff6fffffffff7dffffff501b00aa0302d05000000001e0c6fedfb11fffe4f0e4e4f6ebe1f3ffe4ff55fcfd2faffffffffe1f39900f00080480a0e4e4e4c880411e3811d0e4e38cc3c3c3c7b89cb10000000000c3334141418422140
  | 1, 1 => 0xfffffddfcfffffffffffffebff9924f80080492aaedededdc80411924ff4484492aafffffffc804110360fee0401b0f1b1b1b341e0c049244ff506dbffffff6ddffffd1db699f8c46dbff7d7d7dffbbdd1a281140a6c30883c3c3c7880435fc0f011f8900008080800241228
  | 1, 2 => 0xffff899d0fffffedededdfebfd1e201150e4e00c03434346b81c31fff99f8e6fffff7d7d7dffbbdf51c7ee0f191c430c2c2c2806430afffddfff6f3cccbebe3c7bddeb56db62bb7bfff55ffedff03ffffe00000000001b0f090909140a0c0fffd899f0fffffeded6ddfebff1
  | 1, 3 => 0xb6dbb00afdb6aa2424fffc8043ffc0f011f8fc0f0e4e4e4cbe1f39e7911f0eff3ccc3c3c3c7b99cbfe3811f0e6e79dd3c3c3c7bbbdf5fc9f011fbfe4f0e4e4e4cbe1f3ffff99f8c4fffff7d7d7dffbbdd16db44ff7bb6d55ffff0003fffee49200bb5024955000000037fbc0
  | 1, 4 => 0xfffcccc00fffffffff4995aadc0fff88882bfffff494949952a9ee01b00aa0303f0f090909141e0c6fffddfff6fffffffff7dffffff503f0fee070360a1b1b1b34140066c966777bfff50ffffff03fff3efff99f8e6fe4f0747474ebb1d351c7ee0c001c733c3c3c38422140
  | 1, 5 => 0xb6dbb00affffff6d6dfffdaadff03a05ee060390d1b1b18301e0c4fedfb11ffff6fae4e4ffffe1f3fb40b000a8d80a00000e4c800039fff99d8e4fffff7d7d7dffabdf1924ff44846dbfffffffffdaadd1000000000492aa6d6d6ddc80411fff99fbfffffff7d7d7dfffffff
  | 1, 6 => 0x24922222bfff33ff41ff87fe17ee3811c084e38cc3c3c3c7988c9182055448441088ffff3c7880411ffff899f8fffffc9c9c9976bbe824922222bfff0fff09ff17fe0fe924ff4484480a0f6f6f6e88041124922222bfffaaff00ffdffe03fe3855f4e6e38ccbebe3c7b99cb5
  | 1, 7 => 0xfffffffffffffffffffffffffffffff899f892400808080024122802d0b00070360a00001b340000649244ff5024955ffff0003fffc0924cc4400492aaffff499480400efb11fbfff3ccc3c3c3c7bddebfeba5099f0e79ddeded2c5bebff1e281110e6e30c824243c7b81c35
  | 1, 8 => 0xdb6f899d06dbffedededdfebfd100066040000000828282000000024900002b92400000000000002effffffffffffffffffffffffffffff99f8e6924001010102211024e3a15fee6e39cd3f3f3c7b9fcf5e3811f0e6e38cc3c3c3c7b99cb5fe49950e4fd2fa7d7d7dffa1d31
  | 1, 9 => 0x61800b062a284400000003198a4fffffffffdb6aa9292fffe5523fb6dbb00af92400000092200002efc0f011f8fc3f3e5e5e5cfe3f79ef811f1fef78dc3c3c3c7bf9fbd0007777d400000b6b6b66ad561124966662bfff00ff92ff03fe03efffee8c00fffffcbcbcb952a9c0
  | 1, 10 => 0xfffcccc00fffffdbdb49952a9c0fc09010e0fc0f0646464cba1d3149244ff5024955ffff244bfffd14804011506c0f0e4e464cbe1f11ffff899f8db6aaedededdec163949244ff506dbffffff6ddffffd1000000000249556d6d0001aadc0cb255ffd441088bebe3c7ad5611
  | 1, 11 => 0xfc5fa11f9fc6f2e4e4e7cfe1f3b6db00bb7bfffff6d6d6ddffffff24922222bfff00ff24ff4bfe43ffff99f8e6db6aa7d7d7dfe91435fc0f455f8fc0f0f6f6e4cbe1f39e3811f3ffe38cc3c3c3c7bddebfffffffffffffffdbdbdbb77fbeee3811f0e6e3bcf3d3d3d7f9bcf5
  | 1, 12 => 0xfc0f011f8fdbffedededdfebff90000000006c0f0646464c9a0d1124922222bfff55ff00ff03fe9fe49244ff5024955ffff0003fffc0ffffcfff8fffffffffeddfffff949240995024955eded0003ebfc049244ff5024955ffff0003fffc0fc0d011f0fc0f0e4e464cbe1f31
  | 1, 13 => 0x145aa0009186220000c3840000afffccff50fffffdbdb49977fbc0ffffffce6fffffffffffffbbdf5b6dbb00afdb6aa0000dbb40002e24922222bffff0ff64ffcbfed3f00000000024955000000012a9c024966662b92400929292025402ea697766affff88ffffff7bfe43f
  | 1, 14 => 0x1c7ee0f1918622c3c3c3844420a186ee0f100c333c3c3c38466340820114084618cc3c3c3c7988c91f7dbbf0effbeee3c3cffff99cbfa281100a6c308800003c7800035fffffddfcfffffdbdbdbb76bbe8924ee0400492aacbcbcb9400000fff99f8e6fffff595959b73b9e4
  | 1, 15 => 0xfd2f4fff8900009292800255228ff6fffffcfdbffffffffffffff9fffffcc84ffffffffffffdaadd1e3855f4e6e38ccffff3c7b99cb5d34fff4c469aeeffffffff99c91fffffffffb6d55929292237fbee6db00bb7b92400000000025522ee3b11fae7e3dcd3c3c3c7b9fcf7
  | 2, 0 => 0xfff888800fffff6d6d6dddaadd1fc0f455f8fc0f0ffffe4cbe1f39fbefffff6efbffffffffffffff5000444400000009292000000000ffffffffffbeeeffffffffddebffffffffffffcfcfefefefbfdfbf1c7ee0f1910400828282004420afffffcc84924009292922000000
  | 2, 1 => 0x337b00000000000025522efe4ff55fcd92aafffffffec1639fff88f840fffff7d7d4997bbdc0f3cfff4e6820009292922211024924ff448400000ffff9220804000000000000000024242448804110240f44040120a1b1b1b3400000ffaf5fffeff9fdfffffcfbffffd
  | 2, 2 => 0xfffccff50fffffffff4997fffc0fffffffffda4a0f6f6f6ead563f49244ff5024050f6f60003f5f00e9254fff0e49d5ffff244bffff1db6ffffd424955ffff9223fffc0fffccff50924009292000255200fffffffff92400ffff9222d562effffffffffffffffffdbb7fffee
  | 2, 3 => 0x3300af000000000b6680003ffffc89950fffffeded4997ebfc0fffffffffff6fafffffffff5f3ffd2f4fff8b4955ffff8003fffe841044f44020844ffff000399c80db6ffffd4000009292922255200ffffffffff7dddffffbe7bfffff03f0fee07024001212122014006
  | 2, 4 => 0xeba55fff6a6955ffff1023fffe4f3cfff4e6cb2aafffffffe91435ffffffffffedf5fffff6ebffffffffffffd4ffffffffffffffffd1fffbb88affffff4949fffd2a9ff082440f1004111c3c3000066340fd2f4fff8fc0f0f6f6e4cbf5f39db6ffffd4492aafffffffed5611
  | 2, 5 => 0x49244ff5000000ffff0002d5600fffffffffb2c44bebe9223ddeaef24ff54e4e92eaffffffff81c31ffffffffff24c0b6b6b66bd5e3ffff88bb7bfffff494949977fbeefffffffffb6450f6f69223f5f2e01204ee00009051b1b00001e0c0d92f4ffd06c9f5ffffe4cbfffd1
  | 2, 6 => 0xf3cfff4e6e38ccbebebe7b99cb548044555024050ffff0003e1f00fffffffffffffffffffffffffff900f44480480a0ffffe4c880411fffffffffffffffffffffffffffffcfff5feffafefffffffff9fbdda4ff55d46d2faffffffffe1f11924ff448441088bebebe7880411
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 312 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 312 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 312 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 312 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 12
  | 7 => 517
  | 8 => 545
  | 9 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xeca15ad2dba0352bc81fb033aba40e28ab47dc4c7b916ada6ea08cc26720e1d5392fa02b2ba2e984162aac8b0f333ed1
  | 7, 0 => 0x1e106b711df8bd821daf3f791cc097de1cbc460c1c9b82401b45b203193520121931313f19011df918c30b6f1848586617fc2e0c17e67a6017bf34b416d9da46166030cc161547e015c9631713cca60e13b0aa69137d159a130fd46b12ba189012344f22122445001217d09b120d0f3e1100ace410b9f68f105fae6e0facef040f951dac0e21401d0e18e35e0e150fb00d16d6460bf766050b20270b0ac3c2f00a91bd830a5779500a35e04f09cbe13e07de760e07b3f6a5079798d60703f3cf0593684104c9cdcd04bc78390406ef93037b898702d6b59702cd2a11029be8b60285c8da025be68501c7c30c0184448501520e1400ddacaa00babb9b002bd691
  | 7, 1 => 0x414c2a244062af313f84e48c3d79f0be3ba5b52b3abf5c353a6e72be3a6750383a1647b4399419c3395d73d237f4cfd0372418d3371bbcba35d2ac593550415f347ab70e3449995d33fc8fad336af7b632b0d2f1327dfa0530be63352f30353c2f2ce4cc2df7d7e62dc3e1b02db8c1c32d5eedfb2d0125432ceb14d92cc663a72c9af34c2c89e7172bb7946e2ba14e5f2b9b32122acf5be02a9d141729e3487528e7344628a985ec27085b0226bde4b6268b58172636069326041914259602d1255ab8c624b2ba8123daaaca23d66c012398168022c0e182222f34b621fd997521758c332141864720d7c669208cecac200418631ef776ca1e7de7211e15127d
  | 7, 2 => 0x64e7d4c564b2fce36401096263e67dd563e0daa363598c06630aa44262f6364962af59116237f403610e0eaf610723525e5e75555e2af37d5e21f32a5d97544d5d2738d75d2251fb5af9d14a5aa9b1995a42c9925a1bef285886daca577cac465756bf36567627c1566cd1dc563cbfc75554c4da554a7fa6548979ee53fe502252e892b352d7e4e851b27c0b5105728150f65963508cb8124fee32ef4f794c924ea2c82e4ddd2f934dcababa4d5727714d3e1ed84cc975b84c83a5fa49dd75b748a074f0484b38dc4844f7ff470492d1453a480944f1bd3d44e89d0944c5664a449cab7f445e0ad843dcc8b442a6cd16428bfec1425cbab8421dfd1941c9edef
  | 7, 3 => 0x87e6404787b34bc3875bae1686f5959186b263aa867a87588647bd1d85a470548597b3f085325e86848f9194847892e4841b59318418d0d183c5bdc9828287ca82688dbc81f16497817ed133813e467880b062338096d1e3800a23d07f3130157ea358697e36f1407e1a41d17d6d98b07d6c15fc7d13eaf27cc47f257c1fa97c7bfbc7d07b694c667b3c6fc47b35cfc17ace9623786ac26e775bb92977235fb076689af474d6c80571b922287199e6aa6fea429c6fe18a426f8e2c086e295eb96df680d76d3864836cf2899a6ca2f2a26c85ab036c236a166c15e9156af397156a31dc946a2a681b67bc2ba9679e92206770f19466fc8cd36522b22b6508fb09
  | 7, 4 => 0xa6572f44a637c91aa5d11986a53e5d47a50c7fa5a4cde5cda4c9cd0ba30fcab5a2ed63c6a2d128c4a1cdfa4aa1805d3ea11191f4a0ea9daaa0d8e4b1a086f35a9f9ed0dc9ec525f09e937c8b9d94ea5e9d1992669ca7c3f99ad50d409a8f70539a552cae9a53094c9a1a2efb9950a611993a630598d14287985979a3984822e495c5ea9c956f33f795100f30949c6867933652cc92857c2b9274984b91a06b6c9066cae3900766c28f9cdb348f976fe08f212ce38eec82708eaf71d78eac1c1c8d6196138d580b3b8d31ab898d2a907c8c5bedf68aabbf458aa6c8a88a6c67b38a36db318a344baf8a20c07f89a8159289602e078949df09883a1e2887ef607b
  | 7, 5 => 0xc47709d4c43be9b6c3418c63c2cd0c77c295c503c2931cfdc24e5a2fc219e298c16ce0f6c1498822c07bc497bfd91259bf9e4578bdcc3961bdb64b1ebcf6d852bcb8b0f6bcb49530bbdb24e1bb3418a8bac837e2ba8f6825ba2102eeb9375b9fb8d73c9cb7d46b43b7ae08a2b777c4cfb7599c14b754e947b60cddb8b5c738d6b5a276e4b5a174f8b5582c3eb4dfba77b4c678f3b4b13997b398956eb350a29bb2df2d80b2de4f3db288bb04b17be717b03607c1aff3f7a7afcd29d1afbaf1aeafa095e0af95b2a8ae532b4aadbe34a5abfe9dd5abb50135ab8d39dcaac1d3c5aaadbb11aa706fdcaa2adcf2a89574a1a890d603a8069e47a6eefa16a6b27d86
  | 7, 6 => 0xe3d9d697e396347fe38db4d9e23cc773e238abade1ed1569e13de105e0dd078ce0c3e70de0943642e02ea024debad3e1de8d753add335a0edd29083cdd2554b7dd1950dedd17d239dc71d6f2dc4e494fdb8828b0db7056dcdb2c0f0edae8fa02d9bea2ced74fbb92d65bd110d6377cd4d633f60ad6037abbd5723b89d515bb5fd4faffb6d4ce9e62d4a2d4acd3885ee8d3628d8ed1f036bad0f9b3c2d04ea1a9d02833bacf1008b0cefcf6b9cebd5b67ce26e691ce143b7dcdf784aecdd1fc9ccd3d5fe9cc731093cc478247cb176c72ca6087f4c9544dabc945605bc8f6e72fc861f688c7c61fb2c7560acdc7383d11c6ac3bd8c5c05a0ac5786091c56630fa
  | 7, 7 => 0xfd9364acfd8d0b63fcead502fc792c06fc5978d2fc29c4fafbe72895fbb3eaeffb7b65c8fb1c3dc9f9b12052f92eead1f8534844f7aedcd5f72cb833f6e1796ff6819ca5f64e45d9f48dc47df47418e3f4411448f4119e02f3aafd0ef39be306f3643e79f2f19ae5f2d5091bf1ee5b8bf128040befb97255ef7bc3b0ef20aaeeeefdf988ee587d50ee4b3756ee0f2c2aedb5ee6dedab5e4fed7f06a7ed0bb7c8ecfdd758ecda214aebf8487bebbf6fd7eb81f638eb38e9ffeab87239ea43a18ae9f35729e9d6bf0ce9c8c069e98c43d9e93c2cf6e8eb90d0e8d49d57e7c77049e772088ce603d098e5eb0704e5e99108e500e72fe4cb9d88e485ba91e3e840e8
  | 7, 8 => 0xff8e5b83ff5f177aff17005dff15231afdc5db20
  | 8, 0 => 0x1b23c1681aea0a4d1a80a4a91a69146e1a017ca419cec221194af0fa190c087618668b0217beeb92168f19c115ecdf7b144d75e413d5d67113a62290136e7e0313172ba712afea6011f56dd811a74fbc117210dd1147512f1133706110fb98ac0ff72b020f8b0a810f3fa5900ebc67fb0dd52f760dcb36fc0dc84fe20d3268a60c61d3620c5d09e50c3965cf0c0d30c80b15f2c70b0609310ab35a530a7b81a90a39349c09d68ccf09b19a3509362f25090539cd088e2d480833f08107db97c8078c2302074f616d068504fc05dedabf053879fc03b7b653039fa6b50373a72902aad2c502364b0c00e490f200e34df100ddf2a30028e6e600274461002734cd
  | 8, 1 => 0x40bb7374404f1c0b4004bb263ef803273e95daab3d5b38783d4653de3d421e443c72e43a3ad1ad2e3ac0c3fa3a5d6d8d39d18c61394fb8b438e1339038b5980338066d9637933a55378e462f375cae6736b8da2f36a4a3bc3674907336703f89360b263135d682b235758c3a3517af45348ca959346eef693415ef4932b0d2f1327bf05331f62cad31a908833158e5f7313616a930f8a7682eeb9d9e2ee480802e4d59812dbc729b2c54b4db2ae1f8ba2a709c1529c14690292cd5a0281f543527dc96a0265163082603f20d24ebbc0224582c842386ef39237eb47f2337f35b22a83ace20e76f1520d53b2f1f62a8161e4a28f41ceb37d71c429a3b1c21cf93
  | 8, 2 => 0x595bcad858d9d417586cdc5d5709eed657071c3856dcfc7455eec6f455ca6f1f54faa4b654e7127f546fb41b53580fea53064a7252f4ce4052da947052c743405288adbf5259d3f65148bef55132e2df50a5f51e4fd860234f47666b4f23b3f54d654bd94d625a1e4d60ad1d4d1f0d0a4cf0092e4c976bcf4c197ce34beff0934b8bd0864b7de2204b68370a4ad6c4c94999d4f84982a83a493fdda948c49ed0479eb2bf4732c7a146710d20465f8381462e36a1460f732745f21165455186bb454ab35b45189047451304ac44fac76444bce07c443d19be43ce3f714340ea8c43007ac44273a13c426ce24241a5e610416b83fa4127055141063c8740c7e707
  | 8, 3 => 0x748f851c7433b9e773f5bfea731551ac723112c2716e180b712e11c771246430709f29e0702538916ffad12e6fed42076fe334a96e9f6f316ddf9bf86db13d6a6d7021b16ce1db266be756ea6bdfc9916ba28d866aad1ab56a971b2969f7689d69dfb6346990f2506905f1de687be4eb67fd978d679d2e7c668492776633c4bb65a07173658d4dec6589e6d065386bc5650d018564fe0ced63e0daa36341849a632cf89862e4a8246256236e61f6fab761ea5a3f61acaf4061aab76f615fcb7161437d3a610435b360e2837260800df65fe8db155faa0f485f0070025e76f40d5cd9d4965ccd19515c09abb45b642e405b104e755abc8ed05a5db14f5a10bfd6
  | 8, 4 => 0x90063eec8f7b7f1a8ed83cbc8e6174548dbb17a38d217f1f8c564a1f8c2c63ac8bd5dd3d8b44b64e8b313f378abc432d8a31c075891d8b73878bfb77873abcfc86ca8c49863e8dca85f394f38552cf1785096e75848e733984833e2e847d64f584515c6283f51b85838f11738335bccb8245fc6c8166b812805cdfa17fc58d287f4e6f717ee8f9c37edfe1557e66cd0b7e439ce07df89e587dbe67387c5139427bf5a68f7b560a617b4f81ea7b4906297b0410d47a7d51517a73dcc579925e63796de2c778e8b0d578dc266778bbf1df781bbe8877f911f8778082467761408c7703944876ccd572769239d87610422375ae762f758352767579939174c2d76b
  | 8, 5 => 0xadeac070ad2b887fac0707d9ab74272cab2c30bbaa8f5ebaaa57ed2ba9dcb0daa89c5e09a8836763a8249728a7b45779a7451c10a6c36e48a6132c8fa4bc5e18a493f4f9a46d1040a390573ea34944c9a2dc573ea2b5914ca1b7ccb9a12276089fdffdca9f665d639e80c2f39e6b37349e57715f9e2ebeaa9db428559d88b8ae9d7dd3be9d74f3089d5b548d9d4346a79c35912b9b53d3019af4a6149a1f044199d191d899b0d3c299a889eb999d40fd9980045f9953801d980b9786973e1753971576b396d0746a969dce769631d63d95cf9faa95a94f0e95a5e4029510fdda948ea477946db52f9430861d93ed392e92e93b1e924c0e4490bdf752904481bd
  | 8, 6 => 0xcf2bfc21cf2a06eacee4c0d7ce984a8ace077de0cdfdc547cd1d64afcd087d4bccf7257bccaea0ebcbf8a2e1cb4cccc0cad798a1caa8a944c88e04d1c8056c20c7b2b977c74fc98cc6ff1725c5abd254c404d970c3b2d527c397ce49c31a71ffc289f395c2838668c23db30dc05ae385c01f313fbf932072bf203be4bf043721be46a967bde04f65bd29a123bceb6dddbca76cc7bc1bf5eebbfe3380bbe65413bb8c1028baf6b536ba7e2584b94a71c2b8d96746b8c5c946b87c35b6b7f3667ab6e81122b6c6f64cb68da774b4bc9425b3a73663b36f1e86b2eae545b2b08fa7b1c03c6db1b07a29b1835a13b0ba412eafe6373aafb0ccd5aec60e88ae13f666
  | 8, 7 => 0xef56e089ef463ff4ed407379ed2e727aecdca221ec49cb77ebedfa60eb9a0147eb937f53ea6b2033e9c11186e955a311e8083267e7a23e5ee7919837e7484ecae682d354e646e807e5b9d19ce5b3348ae591dc4ae4fa4eb6e4f1973be42de242e1daa23be15a8946e04b7191dfdc66f4df333469def13f23ded08536de2301cdddcd5c28dd4e61d9dcdb46dbdcae7700db9cc1d4da40aaa2da3bba91d9ce1a0cd980a4dad92f797bd909a4cbd8a178c2d8a058a1d85ec19bd76b586dd744e4e4d70629ebd6d9413cd64c5e49d5a17579d56e1b5dd56a2110d3803890d303e22ad2ef3c3dd2cc32a8d12c9509d0cad57cd0a58c92d0198869cf539ec1cf3c511c
  | 8, 8 => 0xff4ee851fdcbb131fd95197efc481500fbb7c077fb8c9ad2fb7f6cb6fb443382fa8ae9a3f9cf5244f8213c27f7e6f7f4f5b7f4c5f589f083f4ea3e47f4d53b27f4ae1d67f4063ffcf4062968f3f7ad9df3b5d1abf3481209f2d80fa1f2d2750bf2a17b2cf1714c2bf1585dc2f11ca230f110d2ecf0cb414af08bbb4af023cf4bef602a22
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f1b3c92fc9544dabc2f82f95ac905a359222e77085e9baae7b9511f56992b6f763e0daa35c4f4d0e4d8b8bdc475dbbe82eaf1240227957f719d9378511f2fca40ebf39420c51f0e90542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x40910080095038804006a81c402000000210400000000008000e04880400c422a402000000e1040002c0a9008000a038804000d202402000180e20100000080820001645480400c219240200068c02010002c2a90080095250804008281c40200000000060003207100800000484100000000008000010010400000000028000000000c00ca98040319454c0301000000000046505300c04000000000400054c0201
  | 1 => 0x1024010080099300804000b024402003000e20100202051008010101880400c018a40200631012010032a8290080180354804004a8244020046402201000000b080800d5048804000502440200464062010000c0910080180324804008a9804020000006104003086a90080000058410000b01c40200154c02010032a80900800c0048804000029820800214842010018260100800c932080400ca1924020016015201
  | 2 => 0x20a601008001640480400c210240200464d42010018a6210080101254804008a80440200404d52010002c0510080016018804000c9284020041416201000348290080059350804000a82440200058022010000c0510080000300404002a824402004140a201000aa2a100800d800880400010144020060055201000040310080101058804000a81c40200414022010022a0710080015050804002a81c40200354d4201
  | 3 => 0x348a90080105154804000a80440200650c5201000aa0110080195028804000b12a40200644162010002c6a90080101054804000b20a4020065081201002022a90080095028804000b180402003540a2010012a03100800d5018804000101c40200414952010020a6a90080000350410008c9804020025402201001800510080180434804006a8044020010440201001800310080115028804008a80c402004040e201
  | 4 => 0x6288080000424404000012a20200000551010000060880800004344040000082202000001210100000030808000010040400002022020000015101000004088080000150404000020a202000011510100000620808000021440400001aa202000000e101000000108080000028404000a81440200054062010012a6010080055028804006a98040200414152010022a4a90080055018804008a9aa402006540e201
  | 5 => 0x25040400001082020000080101000000a08080000324404000019020200000d4101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x30603030503020403020100
  | 7, 0 => 0x1807171607030715080814130c120c09110307100f0e0c0d0c080b0a09070807
  | 7, 1 => 0x26250313240c13231b2221032009030c1f1c1e1d091c0807071b081a190c0903
  | 7, 2 => 0x30070c0c0c18182f0a0a2c2e2d2c2b2a03290c07091828070a1b1b09070c27
  | 7, 3 => 0x72a3b083a1b390338090a2a06373609352c033433321a1c03030107090c0331
  | 7, 4 => 0x45090c072c0c070c440707030909430a4241091008403f0b071a083e3d3c0707
  | 7, 5 => 0x3074b0c1b4a05030307260307080e07070c200c074909030c48034707460719
  | 7, 6 => 0x70c071b5425035334520c510c50071c09422a4f074e1b03030a071b0c4d094c
  | 7, 7 => 0x3f4e1a030715573e080a180a482c013b560c1b552c3309073a1b070739380a03
  | 7, 8 => 0x8090c194b075d440c070c5c360709070708035b0c0309075a3359071b2b5840
  | 7, 9 => 0x4a0907090368672c666564131f630c620c07070349611c072a03605f4703105e
  | 7, 10 => 0x1036e03096d2f48501c0c03420b1b6c4f03076b53036a03691c0c03074c182c
  | 7, 11 => 0x955332c11096a0c1b03030e0d750774732a03723e71537008521c31076f1c0c
  | 7, 12 => 0x72d080c1f0c79785b1b770825181c033d182b16641b57081c15761418090956
  | 7, 13 => 0x2a7f2e7e2a7d402907072c072c3e087c03602a5f59381b2c247b25234b225d7a
  | 7, 14 => 0x1b18036186698507068403260c830c073382313081801b670c19662f03641863
  | 7, 15 => 0x771092a0a03011b1b43091c896d0c071b482a8803072520200b366207038709
  | 7, 16 => 0x3d3c0c073e
  | 8, 0 => 0x4e8e8d0c090a098c031b0909094e0c1b030c8b1b071b09080c091b078b1c8a09
  | 8, 1 => 0x1b0909984e8c8a97968c183395099494932c0c92918d0909908f0c0c07034e03
  | 8, 2 => 0x970303959b09958b038b2a91090a980709952a079a99070c1b093391958a9609
  | 8, 3 => 0x9e8c09071b1b0c8a09079d1b91098b33949c0c071c081b98338f071c954e8c33
  | 8, 4 => 0x4e189708078b2c092c0c0c03a194031b8a07951b07a0919f1b1c0309970c0707
  | 8, 5 => 0x9188b1c0c91070c2c0391090790a2988f09954e07908a8b096a0918908c998b
  | 8, 6 => 0x1b038a9c331b1b91032a8a090c0797032a0c07078a8b989709189796338c8c91
  | 8, 7 => 0x79b0c099703900a2c95078d1b2a9103188a0c8b8c9f91950c2c09091b1b9909
  | 8, 8 => 0x99509979c079d0309a533a494091b4e98a3090933a18c0995910c8a3307970c
  | 8, 9 => 0xa2910c090c0807953303098b339b0ca0079f09071b8b4e07070c4e2a8a080908
  | 8, 10 => 0x98098c979e078a1b4ea51b958b0933a697074e9809910c03079c4e091b090333
  | 8, 11 => 0xa607970c07094e8c8e95030a988b0a1b92919795a28a088a8c1b091b1b09070c
  | 8, 12 => 0xa48b8a8c090309a396a18c971b1c0c8d33094e95090a8d8f079109338a03091b
  | 8, 13 => 0x1895090991090997071b0c2c079d980a0c0903330909098b09070ca38c0c071b
  | 8, 14 => 0x7098ca59891a6078a989d078a1b9c91098b0997094e0ca2330c1ba48c938b4e
  | 8, 15 => 0x98330c904e09958e0c078b9309a092030c958a8a09902a4e979a07099e079809
  | 8, 16 => 0x979d978c9833030c0c0998338c8c079196071c07979a03094e090c071b8b0703
  | 8, 17 => 0xc
  | 9, 0 => 0x1b09091b1b091b1b1b091b1b1b1b1b1b1b091b1b1b09
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 9 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 3 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 4 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 5 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 6 => checkCutEntry dom_125 roots_125 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 31 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 31 → Z 6 i = true := (range_split z6_0 z6_16)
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
private theorem z7_480 : ∀ i, 480 ≤ i → i < 486 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 480 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 486 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)))))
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
private theorem z8_496 : ∀ i, 496 ≤ i → i < 506 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 496 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 506 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 z8_496)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 39 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 39 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282365732509966676510859570935496704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102632__k11_aux

theorem PEqualNP.Outside.V_meta_102632__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732509966676510859570935496704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732509966676510859570935496704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102632__k11_aux.upper, PEqualNP.Outside.V_meta_102632__k11_aux.lower⟩
