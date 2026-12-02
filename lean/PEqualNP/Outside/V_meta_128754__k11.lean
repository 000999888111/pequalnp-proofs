import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128754__k11_aux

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

def dom_7 : Nat := 0xff
def goal_7 : Nat := 0xe4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xf0ccccccf0ccccccf0ccccccf0ccccccf0ccccccf0ccccccf0ccccccf0cccccc
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x4040404e4e4e4e404040404e4e4e4e404040404e4e4e4e404040404e4e4e4e4
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xf0e4e4e4f0e4e4e4f0e4e4e4f0e4e4e4f0e4e4e4f0e4e4e4f0e4e4e4f0e4e4e4
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xa4a40404e4e4e4e4a4a40404e4e4e4e4a4a40404e4e4e4e4a4a40404e4e4e4e4
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xa0a00000f0a0a0a0a0a00000f0a0a0a0a0a00000f0a0a0a0a0a00000f0a0a0a0
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xc0c0cf0cccccc000c0c0cf0cccccc000c0c0cf0cccccc000c0c0cf0cccccc
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xa0a40404f0e4e4e4a0a40404f0e4e4e4a0a40404f0e4e4e4a0a40404f0e4e4e4
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_7
def pairsG : List (Nat × Nat) := [(0, 2), (1, 5), (3, 2), (3, 7), (4, 5), (4, 6)]
def r1sG : List Nat := [0, 1, 3, 3, 4, 4]
def r2sG : List Nat := [2, 5, 2, 7, 5, 6]
def mpG : Nat := 0x3f
def pool6G : List Nat := [3311470248450]
def xsM : List Nat := roots_7.map (· &&& dom_7)
def goalM : Nat := goal_7 &&& dom_7
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4bda944
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0ccaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 8 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3030e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ab5a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_7 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_7 goalM u ys) : RunD dom_7 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_7 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_7 roots_7 goal_7 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_7 goal_7 := by
    have h0 : isConstB dom_7 goal_7 = false := by decide +kernel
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

end S_7

theorem low_7 : Lower dom_7 roots_7 goal_7 4 := S_7.noCircuit

namespace S_30
def pairsG : List (Nat × Nat) := [(0, 2), (4, 6), (8, 10), (26, 10), (12, 14), (12, 28), (16, 18), (26, 18), (20, 22), (20, 28), (24, 28), (26, 30)]
def r1sG : List Nat := [0, 4, 8, 26, 12, 12, 16, 26, 20, 20, 24, 26]
def r2sG : List Nat := [2, 6, 10, 10, 14, 28, 18, 18, 22, 28, 28, 30]
def mpG : Nat := 0xfff
def pool6G : List Nat := [28699407811074]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe65a0c41
  | 4, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55550000aa00aa0154000002828282844444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8c84
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc8cbcc88332888
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe0e3ce20f329df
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_30 == dom_30) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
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

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 5 := S_30.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(0, 2), (1, 5), (3, 2), (3, 7), (4, 5), (4, 6), (37, 5), (38, 6), (39, 7), (32, 34), (35, 34), (38, 34)]
def r1sG : List Nat := [0, 1, 3, 3, 4, 4, 37, 38, 39, 32, 35, 38]
def r2sG : List Nat := [2, 5, 2, 7, 5, 6, 5, 6, 7, 34, 34, 34]
def mpG : Nat := 0xfff
def pool6G : List Nat := [43049111650818]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 4 => 36
  | 5 => 19
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfad95aa6f027716eeaf54d3ae7213d63df3f491adb6b3943cb872bd7c7fb9ddec0d57821bd01684ab6fd1efdb6f5a4a5a7119739a6844f3ca16756be9b5b9319900bec0987ebf7b47f93c88b7ea6ce1f7cf1c220747bd7cc70a0ee8d6feb97c76ec2c0b36d592d15630cbc935b1e33ed4b10993f44a2eb9a31fddad72ffd691d2bf21732192ff34914984e800a789a53
  | 5, 0 => 0xc4a547d2bac9b47cba6e77ceb6f5a4a5a7119739a58940fea25e47989b5b931992bf07eb8fe2317a8ac538fc7cf1c22076e5fe7b708f5669661cc8033e9727f53bfcf2ea2b6625b4195b4b5b
  | 6, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa8000000a8ff00000000f0000000f0bb000000bbf000000000cc000000ccaa000000aaa0000000a0
  | 0, 1 => 0xc0000000c055000000554400000044ee0000000000000000ffee000000ee8800000088e0000000e0
  | 0, 2 => 0xec000000ecff0000000f0f0000000f110000001100000000f0f0000000a03300000033fc000000fc
  | 0, 3 => 0xff000000ccff000000f0ff000000aaea000000eafa000000fa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3154143143442883343484142862b4341e14289cb43142d42a98142a82b4329014315494320414314474314814188204
  | 4, 0, 1 => 0x28c4e4309d54315d14b0835428d414328354317224308354314314360aa43154e43144e4316e14b14414315cd4106ab4
  | 4, 0, 2 => 0x18835436040428c314306354
  | 5, 0, 0 => 0x1841aa00c50c53862882a6288205018a27218a20d54d82882a62882e5018aa0a00c51053662882a6288315014415a18aa1057462882a6288295
  | 5, 0, 1 => 0x18a2785405188286814415
  | 6, 0, 0 => 0x314414
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x54cfc09f077f9c0d8c54e140
  | 0, 1 => 0x980ab1880dc003fdce50c9c0
  | 0, 2 => 0xdccfcf60f2310309c0273dfc
  | 0, 3 => 0xfccff0fcedcedfe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x15ae001fa15a000fad15a15a
  | 0, 1 => 0x1a8ea5ea5e001fffff1081fa
  | 0, 2 => 0xfffe05e050001fa15a052fff
  | 0, 3 => 0xfadffaf5a1fa1fa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 29 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 29 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 29 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 29 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 12
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd8a9a924bcff9b00bb4da4f5bac9b47c76e5fe7b4f8f6857480b2d214504d59a3e9727f53694e4722ffabb1e1e5b4ca9
  | 5, 0 => 0xa77179045e2627a4385d57c42b3eec7d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_7 roots_7 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 36 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 36 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 7 := S_39.noCircuit

theorem low_31 : Lower dom_31 roots_31 goal_31 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 2, 3)] (by decide +kernel) (by decide +kernel) low_30

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 2), (1, 5), (3, 2), (3, 7), (4, 5), (4, 6), (37, 5), (38, 6), (39, 7), (16, 18), (17, 21), (19, 18), (19, 23), (20, 21), (20, 22), (54, 22), (32, 34), (35, 34), (38, 34), (37, 53), (39, 55), (48, 50), (49, 53), (51, 50), (54, 50), (51, 55), (52, 53), (54, 55)]
def r1sG : List Nat := [0, 1, 3, 3, 4, 4, 37, 38, 39, 16, 17, 19, 19, 20, 20, 54, 32, 35, 38, 37, 39, 48, 49, 51, 54, 51, 52, 54]
def r2sG : List Nat := [2, 5, 2, 7, 5, 6, 5, 6, 7, 18, 21, 18, 23, 21, 22, 22, 34, 34, 34, 53, 55, 50, 53, 50, 50, 55, 53, 55]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [22158645724677]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 21
  | 5 => 312
  | 6 => 232
  | 7 => 22
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf4264efbf3dd49c0ef703036ded02836cfbbcf90b2dca407b0099ffba3335bab941b0af792c7526c86c55458797442f76f9e9b025710a25c52abf21d4cb4bbe148fca3d43611ced0312c96e11690c667160ffca3
  | 5, 0 => 0x3217f7b031da8ef230d2d2b93087d0602eff9d7a2e6ebae72e6991892e07d9a92dfe65a12deb99262dc0d5a32caf37842c912aec2bede608294c3ae028159163280e3ec226cc88702637505c256e08412502796724c591ba23bd7c7023ac06d52112c25320df3cdc1e8109de1e2da31e1df8810b1db2c3561d217ed71be0de331b825f801b149f371a87a5711a0eab8c18638a5617b9423b179aff0e16338da815bdd65d13bf053012e314db129e43a6122295161109f32210f1d9f40f8970c30e1cb8e90d751e1b0c8e1e120bee6b3e0b77a4e006aaba0f069c994e04660172045ab7b004177a5103536bec02b4d2600246cc45019e40ac01956e55015eb384
  | 5, 1 => 0x6060f6be5fb3a89e5dc512305d1b39185be4a66a5a8a3fc759d20bb659a7fbdf5933722a5878d24c581ce07657e7a625570148f4563f69545633197753f0547b53d20a035367573352d018cb528e8d7f52530b24506b58e14fe2d2b44fdd428c4e91331a4c79ad074c11bd2c4a6787864a59652549841e57494c56c348e54a18488a72014808180f4778c68a4752c6274560ba9b453857c84464b83a4307efb441f758e941c21e98411a5052410986553fc224e33efd720b3e6c27083d8074df3d7803043d3f326e3ca844f03a9efbed3a6a11633968c4c037dde36637835592357c2738356bb2ba3523bd07345eddf333dede7b338f78ed33640722322b6e27
  | 5, 2 => 0x9bd98b619bb1d3f89b3d07e6989ef6a497504d3094cf060b94c3d8c093ff14a992f7dcd591bdccfb90f925ab8e9437b28e6426ae8c479de68c0197c98bb771f78b25719789bb6fe989562653885206a28807983186fc4d1886d7984186d07320847d056b846a38f08434fe9f83b81b7580cf002680b7ab8b7f92e5147ce5968a7b26855a7ab90b8a77f4e05077aef3e2779dfeb476fabc7675d176d174d952277431632073a01ea17335e43e7200ff4a71657eef708aa1ea6f6fa28d6ec17b5c6d6cc1456d459e996cf58cbc6bec380f6bda5a466a30989d69788b91682b9c81681c07a167442b9f664785ae663e5122659c91b364abcd31626d0b0861039b11
  | 5, 3 => 0xd4a533ced3cdd285d18f9ef8d14c2529d0fce35bd08b0252cfa1ef83cf3535d0cc38d61ecbd536d3caa49204ca9b2298c9dd57eac93b6929c8844a22c437da08c302ff1fc1e4ea8cc0e11911c0912a16c05a4e6cc02275dbc01dd98bbff72b5bbf2a503dbf1b8695beab1be9be93cae5bdb787e5bcbcf0ecbc87b69bbc1b317dbb3ddfc3ba5e2504b8c9e0eab8af999bb804ca71b56a2eecb56493f0b4a12997b1284e05b0d41b38b0261a32affea6f4afd380a4af5dab68af06e65cabf8ff77ab88aa31aa0d13c0a9fff9b7a9e08f78a9bbec86a90d2d49a644f84ba52d3158a398ed3ea091896a9f87de599f63e9e29cd255d29cabeedb9c4ac96a9bf75a59
  | 5, 4 => 0xff419536fd536a39fd3eead8fbc0e648fa81412dfa13ba24f9872d11f7f7315cf79fc622f795a6d9f4e43a9bf491e462f33a99f2f2ffc0dbf2800696f26396b7f141aa86f0d4265deec746bded66e41ceca9e9f0ec894feaeb78b91feb4da694e9e6352ee7ecbdd7e79e3ee7e771acb6e702d021e6cba475e63755a9e60288d8e5b6c0afe59b5ebbe50ca78fe4e2c678e2d6b22ee2c63db0e258e36de1a41161e17ca09de085f5a2df9a2d33de14f19bdd4f12eadc8c0506dc75d3b2dc20d91edc1db74fda5d6195d96eeafad8b524c4d8a1bf30d835f070d818a8f8d6660feb
  | 6, 0 => 0x479e5ac5459eca234578ba8f44a985df44846250446534ef4458d44e3f020b743e5066413d7cca673c30fd6d3aa3c6ac3a7a85e139f23b4436a95e29355327d83262073831d366d82f7892332dfe65a12d0dfcc72b02e9f02ad5bb5b2914454a284bd6bb25cd91e9254a53092485f87922afdb2821ce839f2182bb7620430dda1e286fb21db2c3561c43f5f21bc853511b3fc826183709d6180b7bd41760dd5a156d9845153da8bc13c0a5611085cab810710c501056e1ad0fa80a5c0e50dca60e2d2d670ccf06a10bee6b3e0a5e13fe09e256f40843af18066ea6de05d03a1d049f74ca02524f20024a52df0211824901e5f4470176ab7100d1709f007a1d53
  | 6, 1 => 0x81b750a6811e803b8118f01380acfaac7fefaa6e7fcce0a17fc925a97fb17ead7ee32e967e36a1b87cd87af27cd71a4c7cab8c4a7c89c1b179ebcb45792c266a783eeb3e74e14ff773a3229272bcc95f72908bda6fbbb0286f7eb70a6eff0b5a6ed249926e01e2966de3f2776ddf7d246d263ee76cf22bba6b70d9b56b454bb36a62794769788b91687e55e7682c7c1f68111a2b6793abb466643a24659c91b363f25c0d63069edd62457c0660769a715eeb8f225acf0d6c59a155e65996289b5888469257adc6a057181550568436f956438df5551d18f75496adee53a251f4521aea635159c67a4f577b814eae918e4dd5ab314d1a4d744973cb5a49074e7a
  | 6, 2 => 0xceef6877ca21c25cca141635c7af0354c57dab24c4a0223fc3d0cb1dc3900bc2c1ead472c16b656abfb4eddebf6f1de2bc67f6b4bc5f6c20b842626ab7d210b6b710b62fb4d44326b437223bb17c39cbb14e5d99b1452999b0102358aff00714ac3a71beab525bfcab07f9e6aa84bb06aa83fa32a912d827a8d71a2ba82ef62ba6bd2373a5797ee4a542467ea3e41fb8a2103d099eda41989c0908a29adf2fac996aad23990c615596304c259553c75a9367956492096e9e8f1cbef18e6426ae8dfb50e08c479de68bf2a1508ad5df288a5d2de18a3b609887e8588e87ac8133871c65e686d07320869f6fdc856379f18544b8f784f7d11f8289d7c08202ddc9
  | 6, 3 => 0xff936efeff3c613efea998f5fb68c60afb295814fa846335fa7716b0fa5cabccf0447a19eff69d78edb8bde4ed43ddedece08e9decb5009bebabc705e997e195e96d8581e5b18cb7e2d6b22ee129d227e0ba0062dfe6ef12df4f67d6ddcc36e0dd1e0fa6db307044d9d115ebd8b524c4d891550bd887ca38d7555260d70844bdd647c573d6128b22d49ae56cd47c4ea5d45bc09ed3461684d18f9ef8cf4fe8d5
  | 7, 0 => 0xfc6186b5fab4a6aef7570b67ede69525d8f9f269d1cd36f1a3f876e69661eed3963660d18c58126482092a6e6e21827555bbd1f454055a6844608fe23ed527902932dee327b801ee2659db28236d2b7b11927a610322b61c
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x99009900990099f000f000f000f0ee00ee00ee00eeaa000a00aa000aff00ff00000000ff000000ff0000e000e000e000e0bb00bb00bb00bb
  | 0, 1 => 0xf000f0000f000fcc00cc00cc00cc4400440044004466006600660066ee004400ee0044f100f100110011aa00aa00aa00aa0e000e00ee00ee
  | 0, 2 => 0xa000a000a000a0ff00ff00110011f100f100f100f1550055005500550f000f000f000fa500a500a500a55a005a005a005a3c003c003c003c
  | 0, 3 => 0x5f005f005f005fff000000ff000fc300c300c300c3cc00cc00330033ff000000ff00fff000f000a000a0aa00aa00550055f000f000000000
  | 0, 4 => 0xf000f011001100110011cc00cc00440044ff005000ff0050aa00aa00a800a8ff005500ff005500000000ff00fffa00fa00fa00fa
  | 0, 5 => 0xff00ff000a000a33003300330033ff000000ff0055bb00bb00330033ff00ff000f000fff000f00ff000fff004400ff004488008800880088
  | 0, 6 => 0xf0005000f00050af00af00af00af0a000a000a000aec00ec00ec00ecfa00fa00000000ff000f00ff000000000000cc00cc11001100330033
  | 0, 7 => 0xf0000000f000f0fc00fc00fc00fcc000c000c000c00e000e000e000ee000e000000000cc004400cc00440f000f00ff00fffc00fc00cc00cc
  | 0, 8 => 0x13001300130013f800f800f800f800000000fa00fa1f001f001f001fff00ff00f000f0ff00ff00aa00aaaa00aa00000000f300f300330033
  | 0, 9 => 0xff00ff00050005ff000c00ff000cee00ee0000000003000300330033ff00ff0055005555005500000000fa00fa00aa00aafc00fc00ec00ec
  | 0, 10 => 0xfc00fc00000000ff00ff00030003a800a800a800a8dd00dd00dd00ddff00ff00a000a0ff000000ff00ccfe00fe00ee00eef000f000f500f5
  | 0, 11 => 0xf500f500f500f5ff000000ff00f0aa00aa00a000a0fe00fe00fe00feaa000000aa00aaea00ea00ea00ea4c004c004c004cf000f000e000e0
  | 0, 12 => 0xf300f300000000ff000000ff00aace00ce00ce00ceff000a00ff000a0f000f00000000f500f500000000ff00ff000c000ccc00cc00ee00ee
  | 0, 13 => 0xff000300ff000322002200220022ff001100ff001100000000550055ff005f00ff005f57005700570057ff000000ff003300000000ee00ee
  | 0, 14 => 0xe000e000a000a0ff00ff00cc00cccc00cc000000000f000f000a000a7700770077007700000000fc00fc0300030003000350005000500050
  | 0, 15 => 0xfe00fe00000000ff00ff00330033330033000000003f003f003f003ff000f000c000c0ee00ee00ec00ecec00ec00000000c400c400c400c4
  | 1, 0 => 0xf000f5400540054005411001100ff00ffff000500ff0005ff000f00000000cf00cf00cf00cf0c000c000c000c0f000f005f005f
  | 1, 1 => 0xaa00aa00880088ff00ff00ee00eec800c800c800c8ff00550000000000000000330033ff005500ff0000ab00ab00ab00abee00ee00cc00cc
  | 1, 2 => 0xee00ee00aa00aaff00ff00fc00fcff00ff00c000c0ff00ff00880088b300b300b300b305000500050005f300f300f300f330003000300030
  | 1, 3 => 0xfa00fa00f000f0cc00cc00c000c0cc00cc00880088ff00ff00fa00fafc00fc00f000f000000000aa00aa80008000800080
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2180017416021509403060b14403050413403020e12403020e114030209104020f0e0940302010d40302060c403060b094020a06094020609084030206074030605044030201004
  | 4, 0, 1 => 0x3021d0940218170d402061c0941b1a0e09402060e194
  | 5, 0, 0 => 0x2010e09215032d060e0950302062c0952b020e09135030215050952a06180e095032906090d502061805285020e091327503020109265030206250950324060e0950302060e23522060e092150302200e1f5031e060e095
  | 5, 0, 1 => 0x322063a0950220180e175020e0917395023806181450306370e14503020e3635502061834095020618142e50220330e175021a180e09503320e091351b060e09315030206093052f02060e09502092e1321502180509175
  | 5, 0, 2 => 0x2180e1413502060e09455030205094451b060e142150302150e0954302180509502330e0917542021a0e4150302400609502180501095063f0e0921503023e3d145030205093c503020609265020618090d50205013b095
  | 5, 0, 3 => 0x206054d285020618094c54b02060e4a5030220341751602060509503060e090450302490e1751b060e09275030206000952206180e095030206050050302481a095032a0e1413502060509395030206094750302460e175
  | 5, 0, 4 => 0x5302180e0950218092e135030205012851b06092e2150218010e0950352060e0950251061809503020e093c50206053b09502013b0e095023306050950302500e0954f02060e095031b060509503020634285034e0e09135
  | 5, 0, 5 => 0x1602060e09503020609595030258050950206140d215025706050955602060e095030206552e50302140d135032206142e5032a092e135023818091352b2a060e09503020e09445032a0605095030206540d50329060e095
  | 5, 0, 6 => 0x3220e141350302200517503020660095025f180e0955e060e0927502180e095d503025c010950302340109502054d010951b0e091321503021a0509542020605415060e095b215023e3d0921503025a0e175032206090d5
  | 5, 0, 7 => 0x302051413502180e093550366060e095032906140d50302066509502060e552150302062514503640e091350324060e1452b020e0963522060e142152a0e09132150262060e14503020e551350302010e28561020e09135
  | 5, 0, 8 => 0x2060e416c5020605092750302480609503023806145036b060e0950302060e6a5030206340950369060e095024d010e09502060509685026706092e50322060509503021a0e095020605142152b020e141350302580e095
  | 5, 0, 9 => 0x3023d09715030206700d5036f060e095030206001752b02092e1350302343d095023e183d0952b02060509503020614265020618140d5030206006e50322063a145035e060e095421b060e095036d0609265030206050d5
  | 5, 0, 10 => 0x3020678095030251060950302770e0957602067514503020e09745030206057350206180e55502060e09275030206001452206180e1452a180e09135030206094c502060e09685023e573d09502180e1714502060e09725
  | 5, 0, 11 => 0x3023e097c503023e7b09503020926135023818091750302067a0954302180e145021809172e50329060e145030238091350257060e555020618051452f020e091352b02060e0950302010e0950206347909502050913215
  | 5, 0, 12 => 0x302000913503028209815430218092e503020e09805027f0605095025f180e1457e0206097d50233060e145031b060e14503023e0109502060926215032206140d50302150926503063f0e0950302063455502060e14395
  | 5, 0, 13 => 0x52060e09215023306092e5031b06092e5030206170d5021805091350257060e1451b060509215034e060e0950206092e3950384060e09503025f0e70503830e091350206000921576027509135032a060e145030e0904135
  | 5, 0, 14 => 0x20e09391350306370e0950302068814502180e09875160206092650302060e865020605098550302063414503020605555030206002650206054d1452b2a0e0913502180e091f503220605145032a050913503021a0e145
  | 5, 0, 15 => 0x20660092150302052813502180e0913503021a092e5038a060e145021a0e09415420206412e50240061809502330e0913502061809265031b0e09135025706092e50302060e8950302050114503060e095b5032a06092e5
  | 5, 1, 0 => 0x42020e41135020675098b566060e09215036d060509502060e142750249180e17502570e09135020618000950364060e0952a060e09215030265091350302060e555030220172e502064d0e145020605282156102060e095
  | 5, 1, 1 => 0x206142e2150302880913503020628265021a0e0921503023409135030206058f503020e3d5558e02064d09502054d091350302142e13503020e8d1752b02060e145030206051450302010e145038c060e14503020678145
  | 5, 1, 2 => 0x36d060e0952b02180e09503020e17925020501092155e060e0921502180e172850206092e2752b020509135030291099050206090d21502200e1721502064d092e5021834091750302090d135032206092e502063409215
  | 5, 1, 3 => 0x24d0e0913503220e0913503020693095020e141321503023e3d5552b0206092e502064d09265030201092e5
  | 6, 0, 0 => 0x2060509215030206053d096002b020e091350302060e3609600030205091358e030206050960302060e14706024906180e09603023e060e5567e0302060e096530302060e096030206092e13603022006092e60302060e099060302060e096c6940302060e096
  | 6, 0, 1 => 0x302060e0992600030206092650206180e09286030206050926602060e092131602060e09132160220060e0921603025f060e09600030238060950302060e095d60302200e09136960302060e0960302060e09816950302060e09603020605092e60302060e8d096
  | 6, 0, 2 => 0x302060e099960076020675095760302060e1460003020600095030238060e0960302060e0998603020605750960002180e0917503023e060e1460206050e0921603020605094160302060e09356030206970e0968e0302060e0960302050e09136030291060e096
  | 6, 0, 3 => 0x302820e091360302060e000960002060e0939576030206092e60206180e091360302060e17146022006180e096022033060e096004302180e09503023e06092e6030206050921603023e063d09600020618050952b03020e0913602060e09212760302060e09266
  | 6, 0, 4 => 0x32a060e095030249060e0960302180e091767603020e091360003020605285030206092e6e60302060509286023e060e09216020618050e096030246060e09603023e0e09136000233060e095420302060e14600031b060e0957602060e75096032a060e09136
  | 6, 0, 5 => 0x302068809500030206340950302061805096000206054d09500030206142e503025c060509603020609142e60003021a0e095004202060e41542030206092e64202060e0941603020e0913636000257060e0957602060e09216430302060e14603020609172e6
  | 6, 0, 6 => 0x3020e09141364203020e09136030206540e09600030205010950302065a0e09602060e091721603029a060e09600030206090d543030206092e67e030206092e6030206050e28603025f060e146030206092e906000302200e17503020e09171360302200e09176
  | 6, 0, 7 => 0x2064d0e09503025c060e096030206340e0964303020e09136023e06180e0960206054d0e096000322060e0950302060e142e62b02060e091360002060e142150302060e3d1460302060509136030220060509602060e09142160003020e141354202060e09216
  | 6, 0, 8 => 0x3020e0913816000302010e09503029106092e6023e57060e096030205010e0964b0302060e09603020e36091360302060e098b6760206180e0960002060e092750302060e090d60302060e098760302060e097164302060e092160302060e091f6030206880e096
  | 6, 0, 9 => 0x3020e092e136420206180e09600020e091321503020e3d0913603020e09133560302060e097360206180e091760302060e751460302060e093169b0302060e096030206054d0960302060e41146000206092e2150302063d092e6000302092e135002b02060e095
  | 6, 0, 10 => 0x4203021a0e0960302060e0927602060e0921996030206340917603020600092e6430206180e09603020675092e60302060e097060302060e142160302060e9d09602060e092e21603020609412e6000206180e1450302060e9c0960206180e0914602060e3d09216
  | 6, 0, 11 => 0x1b060e09215030206540e146030206820e0960003023e3d09500030206140d50302060e2814603020609140d6000238061809503020e7509136030206092e21600020618092e576030206050962b0302060e09603020e094113603023e06050960302060e17286
  | 6, 0, 12 => 0x302060e140d6023806180e09603020609282e6000302060e5550302061a0e096030206180e1460206180e092e60302060e09556000322060e14500032a0e091350322060e091460206180e3d096030206050917603020e09132160002180e091350302060e144a6
  | 6, 0, 13 => 0x3029e060e09602060e092821603020618092e67603023e060960302060e14136030220060e14603020e092813643030206050960302060e096e60302060501096000302060514503020605091464b0302060e146030220060e17603023e0e3d0964203020605096
  | 6, 0, 14 => 0x302180e09136030206010e0960302060e098f603020e3d09176030206092e7d60302060e097c6030206050e1460302067b0e096
  | 7, 0, 0 => 0x30206050e0960302060e09136030220060e0960003020605095030206180e0960302060e092860302060e09216000206180e0950302060e750960302060e094160302060e092e60002060e092150302060e3d0960003020e0913500030206092e5430302060e096
  | 7, 0, 1 => 0x302060e1450302060e09146420302060e0960302060e09176760302060e09603023e060e096
  | 8, 0, 0 => 0x302060e095
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6b37b3dd1ce1f0bde9dce2c21c0efff81c0fe0fe0091c81c06fb7f7f
  | 0, 1 => 0xd1c9fcfb96998c904808094c84c2bc49c80d3de3f12da1d4e2c21c0e
  | 0, 2 => 0x180140fffe3f1d3de3f1d25e2b12e31e0f0390341fc6fcbe68a787c
  | 0, 3 => 0xfe7febffe0fe0f9758783b96e7b3fe0fe3fd1c81c02da6371d1c81c0
  | 0, 4 => 0x60304216231b968180fe4feb02da194cfe5feb10007e3ffdefdfe
  | 0, 5 => 0xfff9dce4696673fe0fe316fb6773fff9fcffe3fe0ffe4fe80292190c
  | 0, 6 => 0xd04e0b02fb1f4f2c21c0eb9e99ccfde81c0fe3fe00000180c4216633
  | 0, 7 => 0xd00e030f9ef9fc91481802c21c0e91c81c0b8498802e37e3ff9e99cc
  | 0, 8 => 0x4616633f9ef9fc0007c3e6e37e3ffffe1f0fff9dce2da0140d7de7f3
  | 0, 9 => 0xfff83c1fe2fe0cbde81c00616633fffe3f1d258080fde9dcef9e99cc
  | 0, 10 => 0xf9e81c0fff87c329a194cfb7fbbdfff81c0fe0fe0cfde9dced1ce3f1
  | 0, 11 => 0xd3de3f1fe0fe302da0140fdefdfe2c01c0ebde9dceb86988cd1c81c0
  | 0, 12 => 0xd7d81c0fe0fe0ebd69d8efe2fe0e2e30000d3d81c0fff99ccb969d8e
  | 0, 13 => 0xfe1fe030480442fe1fe310006231fe7febfd65e6b3fe0fe330001c0e
  | 0, 14 => 0x91c81c0fff99ccb9681802e31c0ed6de6f3000783c0610603d04e0b0
  | 0, 15 => 0xfde81c0fffe7f346900406eb7e7fd1c81c0bde99ccb9e81c09148180
  | 1, 0 => 0x1e0fd04e0b04217e3ffe1fe01fe38000bf79f8f282180c2e37e3f
  | 1, 1 => 0x2da194cfff9dceb96998cfe580800006633fe5fe802fb1f4fbde99cc
  | 1, 2 => 0xbde9dceffff9fcfff81c0fff99cc47967730210201d7de7f34086070
  | 1, 3 => 0xfdee1f0b968180b96998cffffdfef9ee1f00001c0e0100100
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa101108e58f5fafffffffe583400fff0000ff8fe00e58f5fae58355a
  | 0, 1 => 0xe580a05bb7dbad1a7caa55efeef7ffffea5e580000e58355a1a7ffff
  | 0, 2 => 0xe58355afff0000e58f5fa1a7caa51a70a05fff3f5f000c0a05ef2e57
  | 0, 3 => 0x1a7caa5ff8fe05a10d1a8bb72452ff8ffffe58355ae58caa5e580000
  | 0, 4 => 0xf5fa0000000bb7caa5ff8fea0e58355affffea5000ffffe58f5fa
  | 0, 5 => 0xfff00004482452ff8fea5e582452fff0a05ffffe05ffffea5a101108
  | 0, 6 => 0xe58f4a0fff3f5f0000000fffffffe580000ffffe00000dbad0002452
  | 0, 7 => 0xe58f5fafffffffa10d1a81a70a05e580000bb7daa51a7fffffffdbad
  | 0, 8 => 0xe58f5fa000f5fa1a70a05ffff5fafff355ae580000e582452
  | 0, 9 => 0xfff0a05ffffe05fff00000002452fffcaa51a70000e58355afffffff
  | 0, 10 => 0xfff0000fff0000e58355abb7dbadfff355aff8ffadfffffffe58ffff
  | 0, 11 => 0xfffffffff8fffae58355afffffffe58355ae58f5fa1a7caa5e58f5fa
  | 0, 12 => 0xe580000ff8ff5abb7dbadff8fe001a70000fff0000fff0a05bb7ffff
  | 0, 13 => 0xff8fe004482452ff8fe00000caa5ffffea51a7caa5ff8fe52000ffff
  | 0, 14 => 0xe58355afffdbadbb700001a700005efeef7000ffff0000000000c0a0
  | 0, 15 => 0xfff0000fff245244800005ef2e57e58d1a8ffffffffff0000bb7dbad
  | 1, 0 => 0xa051a7caa5000ffffffffe05fff0000bb7dbad1a70a051a7caa5
  | 1, 1 => 0xe581108fffffffa10d1a8fff00000002452ffffe00e58355afffdbad
  | 1, 2 => 0xfff355affffffffffd1a8fff1108e58355a1a70a05e58f5fa4482452
  | 1, 3 => 0xe58f5fabb7d1a8bb71108ffff5faffff5fa000355aa101108
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 159 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 159 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 159 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 159 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
  | 4 => 3
  | 5 => 376
  | 6 => 246
  | 7 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd7d99f007482772152937a5b
  | 5, 0 => 0x3142b995311129da304642882fc3c6682f36a54b2e8ced382ce6b7e42b722a3e2b65b24e2b42d32029e68fc42871ee692812136827f40b1d27b801ee2697b065260f95b2259bb9512568f764247f2ba42400a811236d2b7b22b25769219d163e1fde185d1fb5d19e1f83c3fa1f3d77f01e3e24b91e372731199d117218fc71051884ecc416dfc61016bb6e011637624e156d984513c108371358f11211927a6110d7a64f103fbfaf0f39930d0ddb20840d62c6d60cba207f0c8ccfdc0bd4379909b7aed10917f063085f5820082b00850721bfeb0642cf580440840b038bbe2203784ca702d6e978021e513501066ea200cba49200992e1f0082a92a0001c86d
  | 5, 1 => 0x5ee665c65cd1e3a05b9cbdc1588846925751e74e5727a8cc570ef6615690dcb55633e83e562535af5598b93a54055a685352b3f852b0563651c0294d51977f29517ea54c50e8c563504e008b4f06fbbf4effafe34eae918e4ea0da424e6893a14d1a4d744cf391774c6f4f4b4b8ad06a4b5cadd04b0381e64af737b149d012ed48a8bb0448447cd34639deba4636e3024578fab74578ba8f457736344549c97f451f143f430711ad42edbc0f4211e93a41aa34c641001cad3f78dc963dc712c73d8b3d343d7a87d63d24fec93b692ddb3ac1e69c39fd607639b01f503937d5ab374a364936e76c8e36ce09ea34dbe8e133817bbe336f186533619ad732746264
  | 5, 2 => 0x8f2b65898eccd9e88e86a03a8d80ca768d6568828c5812648bda43a38b9d3e528af0e00a8a44650f8a2849c889a2bae389993957895e7c298927c2cc88a0b88788285ed987ea163b878fc9a4875267df85e99cb085e7713685d8d3a083e0d78383dd88668362656381fdb5bc81e757ee81b750a681784b968152738b810291377fc925a97fa895c57ec444677d9c817b7b97dc4c7a62361e7940e9f178257242765cb82772c5a4d272bcc95f712742f970b27d536f20b9906eff0b5a6eafe3d76e5f41b46cccc2106ba719676a62794769c9c4ab693ad1dd689743fa68488b3d682c7c1f67c8991067ae26ba60f2cdc66046c3195fced4385fc4b3415eeb8f22
  | 5, 3 => 0xb8bbe3bbb84b97b3b7ea96ccb59c0c79b5036be9b475b753b4710d48b3b87505b20a90c8b19bec3db193a1edb0de8765af4377c3aeb8e09cae34b068addb179bac24c177abce984aab6e768cab49fdafaaac672faa6e0a29a7f99713a6a18532a6845635a655bdbca5e2e6eba58d915fa57e09d0a393dc61a38af00fa33e03e8a32d8f6aa30f76bca1ebab4ba1b890289f40199c9d2df7a29cce6fd19c1137f29b22d4419add48129a6d2ebd9a3c80ae9a065f109893590f988d3659981117b697adf4c89765a7cd9742b3489727560296190a0395bb889d945359b193d866d692dda93092b57b1f92467a11916ceddd90fcfa518fb6c79e8f68c9b78f4b2bce
  | 5, 4 => 0xe2b6b98de227ad91e20c4b9de1755372e1626cf8e0ac5641e068ccc4dfad1a5adf97c325de1ca3cedded8d7fdd32b618dc5ba00ddbe6a6a6dbcb44b2db063916dadc5238d9a8ae12d956bc3ad8e6c094d7ac8694d647c573d6128b22d580fe3ad57c9da6d3db423fd3b39ee0d355d819d2be4b17d2a5b9a9d139ec44d03ebf67cfd84889ceef6877ce76407ccc1ea279cb373542ca9694d5c9fdb87cc8a9c300c86bf323c72162c8c653b78ac57dab24c55144efc4491746c3dbe2e6c3900bc2c346c10dc2e8cb7ac268bc15c1a046dbc16f853cc02c59b9bf73ec01beaa4e93bd942665bd6fbcc3bd5c068abd24aec9bcc8d86fbc713771bbc0772cb932e516
  | 5, 5 => 0xff541501ff276191fea66f86fe90148bfe09731bfda9df5bfcd45d86fcc34dbffc6186b5fbb28218fba6b2a3fb3cc0f1fa97f238fa8a9da7f986a984f8aa2cd8f8539dc3f831d32af7f2866af75bdc30f6e3ed4ff5717b2df53b6042f3e6fcb7f1f0cc3ff109e148f02cda4af001f34bee389d53edbcddb6eda5f5cced0351abecb7fad1ec6f1c45ec37944aebb1124ceb5d0d28eb1f5d16ead1f97bea680634ea623ca5e8fa3ccce7d28a32e7ceb94ee6ed5d2ce6e89c7ce676f3e6e5b5f359e59c8d0ae58a98e4e5812b16e5093c35e45daab9e373bd03e30ca29ee2b935e1
  | 6, 0 => 0x49a9e39048c179d247cf14f8477f15a4458761784451f24c441b9413437a0f7d416dcc4a40c6c3393f9a6a393d22f5d73c7becc63c111c863c031f5737f33d3e37b848e436e6c8b8362910ed3135faf82e91394b2ce3c5992b4844bd2afc17e62aa13bac2932dee32877047326f831bc25dd97ca21b5d50c219efe12216887d12008f5051df3a8581cab59be1bda94ab1831440d17b2a16d164e22461617511115f3423f1570480014a6b234145f961313d1ffbe13a671bc133ae37c1171435f10aca41e105d2045103192430a1c195a09fa3b3c09f08b5809c8234f0728131f065343d60544f15804e9a55003f2196303de45710354b9ec02faf5b500123ceb
  | 6, 1 => 0x8092c7077fbd10297df95a5e7dc654b37d1de78e7cb261947b10204b7a847ae579d197a07959a8bf78d1490b7824b79976dce0a3765cb82775a9ceb274c71c5274afd820744373fa737c8a957325903172c2b7ec71523cd9704b57ba701bb13c6f149ea96edab9be6ebff4bb6e6ed1356dbb24c46d141bb36c5436476beba3996b56a6106b1135ee69b4de3968c866b2685077d1682baec967e1c697663d229665538739642975e761a0bfac602887c15fd736de5f12804e5d68cb145d0008a45c49072357227ddb56da9a8256baafed566a035455bbd1f453083dc552f523db5246f9234f3d47dc4e872d3a4e45fa3b4d0c50454cb41cf04bc868634bae297f
  | 6, 2 => 0xbe4f6e8cbde63789bcf75aecbc45387bbbb63d2abb8aaf28ba154586b8d05902b81aba69b6b65401b30c18cdb28f5217b2148ce0b1ac60bbafbb20acaf4f0081af339d49ae5e83a0aa87ced8a96ded2ca81174c1a75d78c5a6a2efcea60ddcc0a5e2e6eba566d3afa52812d9a3c9ec13a32e1055a22b8d0ea1b33360a13b8999a0dd3c66a0a32fcda0550c9a9f72e8ab9d685ced9ced096a9b722c759a1405af997e9dea97275602970843d39661eed3941ee1eb9375d0cc927f06f491f62c1391225c20910e8eb590aa02728fd40b788f79c49e8f028b4c8cef5f288c5f2bff8b8dabd38b4123388a68fb878a2394ca861e2514854ca4e884d010b882112b26
  | 6, 3 => 0xff793b59fe4e40c0fe3581f2fcf3387dfc045be0fab4a6aef8c743faf8bef261f7218548f5c354f5f54a12e8f283035ff193dbc8f0ed9ce9f01522fbef090bfdecf79b0deb919360eaa6bd03e9a5e9c5e81cb3e7e80e2744e6b13b9ce55b1352e2ec55e1e1dbacfcde1e2226dbfaeb30d9c7a2bed84aa7b3d7dd32b9d7c5a0a7d3806238d32be2dfd1756b53d071de20cfb70366ce7d3e72ce008bdacb1e7674c975fc7bc94cc53dc8be71d0c7bf84efc635aae5c5933e73c53e9485c5095a34c1d0a0cdc0aa4293c06c3a65c03cce37be98f3a0be5bc154
  | 7, 0 => 0xf150752ecb373542bf98b147bef1a836ba2e0454a5e2e6eb67d0cec22352f7d61fde185d199d11721249c6e80ed4e76f0893e084003c1023
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6280c4024103880590031009040a20182990402c82008050007100b000a20120982402800288040007080a040e201628044028102880590011008280e2016000c4028001880482649008000a1014080c402410088040c071008000000103014402d10288058001100a400e2016499040290104806000710080000000
  | 1 => 0x20902402c8104805a201100a1406201648044030132080422051009044020162990402000084050a011009448020140900402c1300805a020900b408520168882402c53108050264100904c82016281c402110188060042900b408120162814402911048048203100b200a2010908240285210804a001100a4402201
  | 2 => 0x100202000184040040880800c810100082202851048050001100a040220148980403012108058264100a14c82016081c402d10188058205100848c820162882402c90388058203100b240a2010101c402020288052203100a140e2016480c402c10088050a05100904c020128980402412008040403100c20c1201
  | 3 => 0x1882020010040400420808008510100180202003244040060880800c5101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x80
  | 5, 0 => 0x50f0038689123040b1220386041c30a1208208101c305080c002
  | 5, 1 => 0xc205003820d801068c8030448082e58a91284081310484102220410
  | 5, 2 => 0x4e3130000012a4448d09e446d09c3620ea23688ea13680f883c74a80
  | 5, 3 => 0x28f0c38bd70a34a442454a44231021680480161a2aad4a454a5408
  | 5, 4 => 0x6c18d9c7001b806c1810010cd0b55845a0000cd90062a94b014b0400
  | 5, 5 => 0xd2131827801e8019c021018dbf3cf9e9c0c00dbc38ece9e00e98b9
  | 5, 6 => 0x46942a9400d3146c4449911c402462000c8d150a436219a3890cd80
  | 5, 7 => 0x120d63100b0386060a7805d3960008b954d0131502342042e6222582
  | 5, 8 => 0x22540281041c2800d2a21060041b0141400a60a8110148dd110001d0
  | 5, 9 => 0x86c608064cc408810d93460c6083000203064d86000075c3a00c1838
  | 5, 10 => 0x975c100ad56522048400035010b6668618866d0124622209d86d2021
  | 5, 11 => 0x80c6d5952c9b2c96c658000120587f2dd4a48c434a
  | 6, 0 => 0x6d6f088116ee36b8db0001976fdb6c32e8cbd76d88b772e00000005b
  | 6, 1 => 0xc831b0cc9732632a5440c1854a8819784081022f5bbd7b10cbcd805b
  | 6, 2 => 0xbf873b6b822f806d8efe100db3de0023336c0540602b92f5b2b83265
  | 6, 3 => 0xc596f0cc400ade6d70036c4daf616d7801501844361031b36b97005e
  | 6, 4 => 0x196f2dc1978ae5103040c2b9ae801184a8c017800cbd84ae21978015
  | 6, 5 => 0x6c56e631974463cf72e63016c000b7704081172f5b116cae5bc20a80
  | 6, 6 => 0xb6300660178467b76ef15b820ae3b820adb11700366c33380b96f167
  | 6, 7 => 0x2e60c002e36bb6f25cb600000bf6c066be57300
  | 7, 0 => 0x408102040810204081020408
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_7 roots_7 4 s ws hint
  | 1 => checkCutEntry dom_39 roots_39 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_304 : ∀ i, 304 ≤ i → i < 312 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 304 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 312 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 z5_256) (range_split z5_272 (range_split z5_288 z5_304)))))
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
private theorem z6_224 : ∀ i, 224 ≤ i → i < 232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 224 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 232 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 22 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 22 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 9 := S_55.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(1, 5), (4, 5), (37, 5), (9, 13), (12, 13), (12, 28), (45, 13), (17, 21), (20, 21), (20, 28), (24, 28), (25, 29), (60, 28), (37, 53), (45, 61), (49, 53), (52, 53), (57, 61), (60, 61)]
def r1sG : List Nat := [1, 4, 37, 9, 12, 12, 45, 17, 20, 20, 24, 25, 60, 37, 45, 49, 52, 57, 60]
def r2sG : List Nat := [5, 5, 5, 13, 13, 28, 13, 21, 21, 28, 28, 29, 28, 53, 61, 53, 53, 61, 61]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [13388423175173, 66164174357813]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 5
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd78f1ee6d0063c2c4e3ad5053b592d2e3a0bcc8d
  | 5, 0 => 0xe3c1d732e335c3d3d56418a1cd7c0010788d0285782e51cd77f3a2c976e6845d7633680f6eaa8555653667d830ead9671010b7e4
  | 6, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080808080808083322000033220000cccc0000cccc0003020302030203020cccccccc00000003333000033000000c0c0c0c0c0c0c0c2222222222222222
  | 0, 1 => 0xcccc0000cccc000000033333333cc88cc88cc88cc88033003300330033cccccccccc00cc03300330033003300c0c00000c0c00003000300030003000
  | 0, 2 => 0x4444444444444444303030303030303cc000000cc000003030303000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1a9274195074198204194804188204
  | 5, 0, 0 => 0x32a833519540928cb10814aa0c00a35040f52a820728cad081465504ea350520519428028caa0814650818ab194205
  | 6, 0, 0 => 0x32a8205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc089a7203cfc047074fe089e7002b9bb2e8cd
  | 0, 1 => 0xc0fe03eef7e7e9a387ff8f9971e2898045070
  | 0, 2 => 0xa2e64a32270e0057044
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd3bfffe83ffd07fffffc001ff883fffffe9df
  | 0, 1 => 0xbe07fffffff9a187ffcf1979e3ffd065e78
  | 0, 2 => 0x2c40000032f107e000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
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

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 7 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 7 := S_61.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 2), (4, 6), (38, 6), (8, 10), (26, 10), (12, 14), (12, 28), (46, 14), (16, 18), (26, 18), (20, 22), (20, 28), (54, 22), (24, 28), (26, 30), (60, 28), (62, 30), (32, 34), (38, 34), (40, 42), (46, 42), (58, 42), (48, 50), (54, 50), (58, 50)]
def r1sG : List Nat := [0, 4, 38, 8, 26, 12, 12, 46, 16, 26, 20, 20, 54, 24, 26, 60, 62, 32, 38, 40, 46, 58, 48, 54, 58]
def r2sG : List Nat := [2, 6, 6, 10, 10, 14, 28, 14, 18, 18, 22, 28, 22, 28, 30, 28, 30, 34, 34, 42, 42, 42, 50, 50, 50]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [68437049213442]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 45
  | 5 => 64
  | 6 => 22
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xff7f693afb9eca1aef230fa9ef0aea53e7b6949bddfc3e3dddcb0b87d8538c20cda39027bea949e4bab10043ba7fcd8db9505cafb88ed469b01dcb6fb001044aafcfd194adc1da508b9d486d89c0721c82402c2b801ba7d67a5d69a1786c707d6fc72f2f69edd1af667534225e84ff195bc53829598127d8588f2b714e8721124c622fae48d4b68e3bf260bc3bc12e0632df32651d5327cd1368363a134235390e64bd26097dec6205790c2f056afc630310a4fa
  | 5, 0 => 0xec84f775e48dcfade276f2b0ddcb0b87ddb691eacc76b31ecc0ede0ecb4a44f7c9e2d608be60ee6dbcda4e93ba7fcd8db081cc25afcfd194ad5cf1a9a95ca7daa92b75249ec973069eacabe19e7b792b9a44a59193787a5492d970df8e9d958c8e77602889d613647b7659437b5fe0e67a48f00472bf2f365dd695665bdad97158003a805520dbb9503469f94a70dfc041682c4a3bc12e063b0dd7453aac50303a5daea33a2c7bed31c95a622b8d307d24f844c324aa313a2495b66f24017aee226651e7218ad9fc1e1ea2291ded6f731a6ed0471a3d9d9117b655ee137ba511134f4da411ea56c111100f440d4f1233058d0937023b7c800213ddd101ad06c9
  | 6, 0 => 0xf438b0ced1229a47b9f5ec8eb88e7d9fa92b75249e7b792b9c0899408159b5297d2307bf616ad6cd4a8681083ee011903a2c7bed2957f7c71ded6f731a3d9d911a38d81412ad22850cca49c00c99170a02274ca801faf53b
  | 7, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa888888aa88888941414141414141428282828280028005050404050504040aaaaaaaa0000000154000001540000028282828280000004444444444444444
  | 0, 1 => 0xa0a0a0a001555554015555540222222002222225050505000000000a000a000a000a00154444445544444468202020282020205550505055505050
  | 0, 2 => 0xa8000000a8000001550101015501010000000002aaaaaaad550555000000000aaaa8888000000004444444444444444282828282828282d550505000000000
  | 0, 3 => 0xa8888888a888888951515151515151520202020202020205555555505050505a0000000a00000015401000154010002aa22222000000004400000044000000
  | 0, 4 => 0xaaaaaaaaaa00000155415541554155422002200220022005500555555005555aaaa0000aaaa00015401540154015400008888880088888d454545400000000
  | 0, 5 => 0xaa80aa80aa80aa815401100154011002aaaa8282aaaa828545400005454000000aa00aa00aa00aa0001555400015556aaaaaaaa82828285555555544444444
  | 0, 6 => 0xa080a080a080a0815555540155555402aa22aa22aa22aa25555444455554444aa00a000aa00a0000154000001540002aaaaaaaaaaa80005500550055000000
  | 0, 7 => 0x5050505050500000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x50218044c218040c224040c24914402180418c00e40c600e408600f40c638d408c2c040ca08640c708940c81c640c214040c210040c20404
  | 4, 0, 1 => 0x64218040c279d408631240c219240c86c0470201141c2195408c6c040da18040c709141d908640c719840d7180408045540d618040864954
  | 4, 0, 2 => 0xc218d40c718e40c21a14702180418039541c218c40c708640c044e40c648e40a0180408c01140c201140c27c64
  | 5, 0, 0 => 0xe2011a96388600f500218c01000c218048c6300ad438c602b50e2192a9690c21805a0308601670c2180588218055438e62c050c218095438e418058e230b01438820115
  | 5, 0, 1 => 0xe3180396388045550c2786016388649550e3b8601400c600e40e3892454308601d58c218c01438c2180588602a5543b4218050c7882194308601850e2b0601430862c05
  | 5, 0, 2 => 0xe388045438e279d58e218c49438e219250e3cc60143180aea50c219b01438c60325c4308601431c218050e4180a9438f01805723880454308602b50e3bc601430860125
  | 5, 0, 3 => 0xe38b801438e2dc050f608601400c7086472388601438c788650e308649430860115002180550320218050e3d4695400c201140c218039400c219240f4086016388c0115
  | 6, 0, 0 => 0xf48e218060e38821806c438e218060e388602b60e388601260e389e18060038c218050e388601d60000c218040038c602b50ed8e218060e38862c0602388630050038e21805a438e21806a038e21806
  | 6, 0, 1 => 0xe388602560f68e218060e3886011602388601550038e201150038e21925
  | 7, 0, 0 => 0x38e21805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xdaf94a25673992b21c8959c84ffc84248788412b2109b55294
  | 0, 1 => 0x63137877bd28210895908408c0705afbded2b2109b5fef6
  | 0, 2 => 0x90e1086d7ca5000def7bd9084fac84212ab5aed4c633b59084
  | 0, 3 => 0xdae94a6d77bd92a2109fff39d00c0004c78a436b2109214210
  | 0, 4 => 0xfff94a6f7fbfa6285213fe2fff0ff884e78be0941ad7b59084
  | 0, 5 => 0xdef97e4c78a43ebffeda1de10630e8387803bfff39cdffd294
  | 0, 6 => 0x4ac8727e7ffe37be5f9f5ff9498f1783007403ffff2939e290
  | 0, 7 => 0x959c84
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffff807f39803d1c001fce6ff0000007a10003d081ff57bf
  | 0, 1 => 0xfe737f85efffc2f7e00000000f470007a10003f9cc01fce6
  | 0, 2 => 0xf420007f39803fffe380000ff0000002a103fc0632000000
  | 0, 3 => 0xffffffffffffc02a94dfe031900f420007a383fc0000014000
  | 0, 4 => 0xfff4200e7f3f87281703fe8ffe0ffa00e7a3e0000001fe0000
  | 0, 5 => 0x1cfe7f0e7a3e383ffcdc1ff40e30b838f802fffff9cdff57bf
  | 0, 6 => 0xfe737e7ffe3ffffffffffff00f4707005c03fffe8039e840
  | 0, 7 => 0x1fc40
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 57 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 57 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 57 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 57 then wireAt i else 0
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
  | 4 => 9
  | 5 => 17
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf6c760d0f00d12dce928f314d00b44f7c9e2d6085de834041e1ea2291ded6f7302e2605d
  | 5, 0 => 0xf18e07f4deb8ba73beb6ec8eb88e7d9fb63a2815ad54f17b915cd87763e269ae4c93db9b482ccf6f473ad308320c5da42c150bc30cca49c00c99170a0a75f43600e8afbd
  | 6, 0 => 0xf9219bcdef945754a4e5cfac20b8053b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc8100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x1eddc
  | 6, 0 => 0xf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 45 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 45 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 22 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 22 → Z 6 i = true := (range_split z6_0 z6_16)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 8 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 8 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 2), (1, 5), (3, 2), (3, 7), (4, 5), (4, 6), (37, 5), (38, 6), (39, 7), (8, 10), (9, 13), (11, 10), (26, 10), (11, 15), (12, 13), (12, 14), (12, 28), (45, 13), (46, 14), (47, 15), (16, 18), (17, 21), (19, 18), (26, 18), (19, 23), (20, 21), (20, 22), (20, 28), (54, 22), (24, 28), (25, 29), (26, 30), (27, 31), (60, 28), (62, 30), (32, 34), (35, 34), (38, 34), (37, 53), (39, 55), (40, 42), (43, 42), (46, 42), (58, 42), (45, 61), (47, 63), (48, 50), (49, 53), (51, 50), (54, 50), (58, 50), (51, 55), (52, 53), (54, 55), (57, 61), (59, 63), (60, 61), (62, 63)]
def r1sG : List Nat := [0, 1, 3, 3, 4, 4, 37, 38, 39, 8, 9, 11, 26, 11, 12, 12, 12, 45, 46, 47, 16, 17, 19, 26, 19, 20, 20, 20, 54, 24, 25, 26, 27, 60, 62, 32, 35, 38, 37, 39, 40, 43, 46, 58, 45, 47, 48, 49, 51, 54, 58, 51, 52, 54, 57, 59, 60, 62]
def r2sG : List Nat := [2, 5, 2, 7, 5, 6, 5, 6, 7, 10, 13, 10, 10, 15, 13, 14, 28, 13, 14, 15, 18, 21, 18, 18, 23, 21, 22, 28, 22, 28, 29, 30, 31, 28, 30, 34, 34, 34, 53, 55, 42, 42, 42, 42, 61, 63, 50, 53, 50, 50, 50, 55, 53, 55, 61, 63, 61, 63]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [51879698629122]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 4
  | 5 => 189
  | 6 => 1334
  | 7 => 1768
  | 8 => 392
  | 9 => 24
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf1c063eab8e996b58e73070168d75293
  | 5, 0 => 0x480dd72747c35bda457a83134550dc604393a40f426d9da941204178411827ff3fe4199d3f4f819a3c5bb1833b3a44b2375334b33662ca7f3638b6133542df2c35331d013466ab6633d78fe430f70de330d735c93086777a2f7534d02e3ee3592cdf77592b5a84ea2b4fdfdf2a7b8c4629b2efce28d7f3c025ae6882246a7ef623755747216c2b03207efe661ffda9d61f7bbd5a1cfb6b311a3c328519865955197218ea1843770c1510f8d614774a4814351c0613fbc9071340c730108655711068c6a60fa656c80e7eaec80e7ce45b0d150c2e0c14b3c30b5cc0410a7a277c0a07d3d909d73ec608bbcf4d08993f560779cd6107536a4a072f2fb000a4c504
  | 5, 1 => 0xa9d98c2aa949d307a8e6bb2da75fd8e1a71d73b9a5e47c88a25b2a419f90e4739eb042b69cefdda198a9587b9795ed0f9740aa19933c22cd9334095491262c62903c7ba18f9c13ff8c2550a98b88d7808b65d3b98b4c0aaf8b18e8e988f3caf3886527bb86e45b77819116257f9571727deaff067c1e0c627c19cca378776198772c83ca72488fa57237ba2a6eaa5f456dc0ab4b6a7f1d1e69f3a9e2691dea00680d46af67734a5365f3299360aef34a5f291b0e5c7758c55c4c247c5bbbf71f546d233353e2bc3f534e8374532967a852bc643b51b9adb0509cdaf6509c57394f0bd0ea4cd75e004c24edf64abd1e2049d028ee48e3efa348cc812f48409174
  | 5, 2 => 0xff7c1664fb12faeef8fec793f797561ff78698b3f7155103f70b1772f57477fff3de7477f39e02c9f395a3dcf334fb0bf18dfd33f149d1d6f128f7ecf0245a99edaca4a6eba88dc1ead30a95ea58a849e818a77fe484d6a0e3bd7011e3ba2684e1656550e1262e87df822754df4cb610de8a38fcdb8a4088d95a34cdd95028c7d9301766d7f4e241d7991d6bd3a81078d2565f52d23e7503cc7cb566cc590591c64cd60dc33bdc9fc0b3b74fbf4bdbd6bcc0a13bb9cfd1cab9cb5cedb9c04720b85e4627b6eed59cb54dc36eb3649d9db251b738b251335bb1774046b02c2146af6853fcae09c37cadf57aeeac60fcfaab8c45fd
  | 6, 0 => 0xca3b5de0c8860980c6c3cc20c5b5b180c4514960c1865500bb025970ba7f0c70b5678010af3fb180ad7c6c50aa481450a8944f50a532bb40a3fef140a1ca50509b8ba7f09a9f76109839f5f09806107094f928809180b3508e6efbd08d2866608c89a8c088e31c60817cd0b080ee65a07e82c8807cebc1607cc1a98077a4967076aee6106ac1d8506aac788069ed58705f0d00905e7c15005e14f4b05d83228052107fd0502ddfa048acab80400276f03ecc48203c14c92032e490f02fcfba802e9e57102e354b502aaa8200280170e023f8c5701f89dbf01d837120168d6e7012097fc011ecdb001152c5601136eef00a2b3500068a47a0065eda4006244bc
  | 6, 1 => 0x184febc51830d83e17ceac1c17c3a69d1796a1231790729317644e4e172038d516ecbd8c16e6de4f16e1a58416d6d09316c5eee916bb1a6316a55a74168561ee1682f9211681d507163ee1681620265c15f51c0615bc7c0e15abcf0f1587335f150b18b914654cbc144a8e7513e41b8f13d5939913727bbf1305faff1298e7531286d9441269e9b011a9344b1173d48c116f94cd1161e45f1151602c10bbc7a4108429ed10703d1a1059603c101dea460fff651f0f70df810f0df8fb0ef6e5330ef68bd70eb242d00ea39feb0ea10fd80e87407a0e818d100e79a70c0dc134f80dbba0880dbad6300db96a2a0d4e49490d1b33590d15450b0ce6ead30cbb088c
  | 6, 2 => 0x254057802492fa20246183a324571d7f244c07b22435e1a12417a42e2358b7b2230c5b4722ea06b922d200e022ced8f722ca147a22c20f2a22b17fe1227c98bf224703be21c2d9ba218302ec214016c7213f2c66213855ba2129292920f2be1c204ed296201efaa41fe34fc91fc812e81f7a32891f5aed031f32b6a61f1bb63a1ed921511ed347951e8beb0d1e7306f91e6309661df05e2f1ddd0f901d7d25a11d663d851d423dc31d3866e01d0a27701ce08dfa1c8aa1191c6cc9c41c3a23a11c1dcdc11c19d1641be50ad01baf56bd1ba8bbfe1a8897791a71d5001a6139c01a190b4419ffa78919ef482b19e4aa7d19a4c6871991a51118eb7c371895840e
  | 6, 3 => 0x31c88ed731bfdf9c3133bd2e310ed4d930d8969f30c7312930629bd0304628eb3031282e300537892ff59bfc2fdf5d752f5891022ee8cbde2e7699a92e65ae532e5d812b2e5585d72de8773b2d93ce0e2d937e052d75c9922d4ed0932d28a3392cebe28b2be796c82be73d6c2bd47e112b6a58a12b4b5f032b449a4c2b3f77e12aab87c52aa168602a9652ee2a836b2f2a4ec36529fb3e5429f628f429eb893b29e680dd29d79c6829bcb7a129b78ded2948d415290ad31b28e6e35128a127052884ead12883c07028794e86283ca41327d91326276bc359275dfb06274ec880274c61cd26b5a8972672637b2664fa9226603ebd258e678325886445257c4ded
  | 6, 4 => 0x3cd5bcbf3cc017003c79bd803c733be33bec5ddb3bc483083bbc95cb3b63b88e3b5af9203b3a44b23afd8a0f3af777873af4fc973af3b84e3af3208d3aea623a3ac559293a66a92b3a505c8d3a4c498939df606639d1eb8a396aa3ac3925a73f390e7f5638e964b638a4bd1a38996d933857ec0c3841c4bd383b0467383a77d137d1bf1f37bf1bf3370875f83707b3ff37023546367749ba35e9ee7535d0dcc4352fea1c35100179349dfaa83490825e345b65d3344ceb5d33e98e2233d88edc33d78fe433cb828633c52d8b33c0503a339a36b6339958133357f6ef32f5f61732eafe2c32cc184a32ad2da332951f293277d31e32530d613245a5cb3213d698
  | 6, 5 => 0x484bb05448354be1480361df47d9102947ca879747741cc4475821f2474560e34736b04446ce433746c97eba46894df5462f16d94616011a45bfd57645a68955458fcc4d458799ed45829c8c457a8313456d4dbb4542974f4514aa4c44fcea2d44c0523b44bd3ff64483c673443e78e94429f149440c545d43e5f55f43bc822c43aebfc6439d7abc434ba7ec432fedd242cad16a4280a2d34274edd6424195f5423109ce4224ddfd41eb1fbe4182607841729d5840d8be8940c2a8894082f255405dcc66404969474046c387401fce323fbf8a8c3f2fa1aa3eba85ff3e9b142e3e9a4cb73e70274a3e6256cb3e214e393e12c7723d6089e83d45543c3cd71bc1
  | 6, 6 => 0x53c94f9a53a488135399cbe3533535615317ee9052fa2f8052f4931a52e6be0452e64f7e52c332e652a4681151aff4b4519224e151551b205131d7c5512202ac51067dce50b101cf50ae103d50a93eb750a17daa5026aee34f9cd0284f85d0be4f2599f44f1097324efb423e4eb81d464ea0d2a04e91c4444e375c9a4df309fc4dcbcf914dc98a5c4db7e2be4db40e514d4f03ca4d0c8ae94cf5e91e4ce64d914cba96ef4c73adc54c6eac734c3c0e534bf3d5964b4e32c04b4d31944b2eba934ab76f764a9ef3bb4a993d914a3ada7e4a1954ce4a0de7e64a085db449f1bf6949b288a0499a357b497bb82d4941df054931c4c848facd01489e19e7485c34eb
  | 6, 7 => 0x607a746d60651c675fced2ec5fb05e9b5f4375785ecaa8905eb484ae5e6a35095e5757665e3446a55e29c35b5e21646e5de40a835dc9701e5dbeadc75d915def5d80508c5d73a3ea5d3c80505ce704d55c270c545bdfc7a35bd592685bb4b87e5b6c088b5b49d8815b33ec8a5b18a40e5ab340be5a3605d159effd2659b0c8955956b601592ee896591f80a658cadade5888625f586b36d5581e652957ed753657a5cc035738c89657258dfa571b0ab0571940a05712abc35700e669565b55415638febf55fba6e9555984d1554cd4ae552bb5fc5516c738550748f454e468db54af943454ae798154a1a400549d97d754761e8b545aa20f542533df53cbfe03
  | 6, 8 => 0x6ca681686c8325366c71a6206bb11afd6ba26c6a6af6d5486ae3bb916ab6a0986a89407d6a2e81196a2801d8698e0e31695f5e086954badd69311f1d6929058e68c485256883e5a26879114e684c7e76680de50a67cb503567c3d5e767ae2a06678fa550676894d766e1a22566ce27cc6666ec9865f535ca65cb661465ab175c659ebb806559d7716512740865096c746493b3bf644ab8116406658a63f1937c63e0c13663d2296663bf2ccd63b6134d6379ff8a62e53e7162b29d4062a07882624afe4a6245b41d6230b0c4622cd8246226dd4d62150d4b61f3af9361eeb3da61c3c7a161c0a98461aecdbb61464e0561201aa5611f8b6660bf81406085f0fe
  | 6, 9 => 0x77401dc676fda5b176c4582a76a07455769fd834768c834e768850e3765dc6cf764757ae761f9a2b761df74c75e880d375e87b8975b8065175af5ef475a76b83758c4baf75717c26754b75e275300ff77505e80e74a0bc917481fe827462ff58745170c374391d8f74297a2b73f197fe73aeedf3738c2933731f84b8731f4010722a283a720778cd72058df371e3f43d710250cf70c4b95470ba012f709fca5e7091f9267029c7e770179f926fd6c27b6fad70736fa037c56f750af36f5883ff6f194c076ee241d66e85df906e135cb26e0b1c366e043c1e6df72f636dd94f3a6dd0a4426daa391a6d999fbb6d5b7d4f6d33dc6e6d307fb06cdd91e96ccdba92
  | 6, 10 => 0x87ddfdd88798e6a787935b09878e82d6878adfb18771de69876cf22b87028d9286d977568648977986252d0d860ab2b986056f77852529d4851f2d3a8511c84084bd950884bbfa3f849fc7968459466c841219e78406bfc7832e4de48302f3d382c13d1182972b7182427e608228b8308167e3fe813155e980f7171f809a70bd805e4ed17f707bdf7f45c8f47f1d5e307f100bf67f09f5357ec0dc987dcc87c27d523e387cea2b947cb0de5c7ba536437b3832d67b2e61c37b1216037af7b8f37a97818d7a8191237a5301377a32175a79bb765779aa718a7998b8a47917bde9782c97a078249e1f781cb2a277f8811f77f0223277d7ea8f77a3f253776a37f9
  | 6, 11 => 0x9370f752936920fd934c3598932df8469325995992d83359920a867691c0c45491877c62915efa7b915d5b8d91440b2790a3c228903a291490122af38fef18ee8fda05a88fd7629a8fac2e848f879da28f0a2c5b8ef63f888ef463db8ee932258ed4a5d28e1bb8678e02ef888ddc8ce18dcd1b348dc9d6ac8d72118a8d6e54878d69cd1c8d623c718d196b648ceb5b758ce9787c8c9e22088c2d3ac28c01b1608bdfb77b8bd44bb78bcc4db38b8de4ab8b15042f8b0abef88afa01168ae10c658a9208c78a77965f8a651b568a45d06e8a3daa578a36901a89ffd24a89f82cc689a806aa892b7069891e122788fcfe5588a1ef3088931dff888ac3358805cfca
  | 6, 12 => 0x9fcfefa69fce9fbe9fbedd939f474cce9f4667b09ef723339edb88ed9e8425029e70ea899e5253b29e492eb09e4115379e2c253c9df29f669def07809db63c1c9d00788b9cc4a53f9ca5562c9c9b16cc9c751a479c4138ae9c1a15d69c0f0cb19b82ce759b77bf609b57192f9b12380c9af060c19a75c60299e668ec99b5bdfa99b553cb99a5241a997c24529954d9bd9948ba8d99179fc898f04cfc9852c3d29850ec64984b41e997d0515397961a619783ff35975b5018972cadd6970d841597094fc8969b231f968e50e895e8281895dc04e09593b86894f7d50b94e3193a94dbd3df94c2ff6194a123eb945f18419459f0289408bba19400d6d693a204ac
  | 6, 13 => 0xab6e03a4ab4ae430aafc1ca8aa98e58baa87f0dcaa60e0e3aa1dd701aa0a1cf9aa08e6d8a9f9e29fa9e8c474a9db422ca8cc5a0fa8bcff48a8a4f0dca89f0061a85d3337a847ef67a80bc995a8079d64a76b0c5ca709c2dea6e82928a6e386d1a69695b1a679a082a666cda1a641e8a0a5e47c88a5dc1d9ba5c60544a5c1ad00a5688b9da546708da5395e22a4df143ba4c6a7aba499dafda48cb83ba43c2b85a3dde868a3d476f2a3b7a139a374a1e0a3095f75a2ec32d5a2d62039a2d5032fa2812bbda219dcb6a1def545a1deba20a1de0e78a19a14e6a1712555a1698f59a152adcda122dee0a105edc1a0f4301ba0c476a5a04df24ea0469f4fa009055a
  | 6, 14 => 0xb8b84a3cb8afca2bb8a08e2bb86175a4b85e8281b82007fdb7d1a042b6cb0e68b6b0ae88b6a9e7aeb6a60560b69f9afcb64d58f5b6488646b63fd412b6396c22b5d347e6b58e00f9b5437567b4788a62b474b0cab461afb7b41e38acb35841c1b2eee35ab2e8352eb2d2edcbb29997b9b23ea595b1cc8574b17049bcb16f998eb0e0f656b0df9398b0cde9d7b092b641b03e1758b0142e15b00d3dedaffa29bdafe94131afaec172af58b366af4a33eeaecc2b59ae62d233ae5062d4ae4fac10ae4cf411ae48495badada12cada5b3efad73f346ad40b40aacf95e3bacc72765aca685adac75a187ac59af4cac498916ac146625abe5daafabac020aab99d814
  | 6, 15 => 0xc4494e70c446098fc427607bc425b3dfc3d9be67c3c84031c3a85e1ec345d1f0c33637b6c2e99638c2d7265ec2aa62b4c2953df6c2814172c280091bc245a93cc23149f2c1f2a3d0c1dcf752c183a0ccc16a005bc11c769ec0c020cbc0a1272dc08bf1e2c06ed45fc01a274ec0014fefbfc9af50bf666da2bf432d98bf079618bef8e3c5becf6bb5becec00dbe61d6eabe4073e1be139075bdeeee03bdb8a417bdb5283abd5138e2bd4824cdbd3750e4bcdaaa82bcd29f79bcc0a13bbcbc85c9bc9e8896bc371945bc29a082bbcc3a82bba566cbbb9ef4dbbb836975bb2d697cbb21ecebbae3eb25bad0e6b9ba933469ba2630fcba2195bbb9c04720b97788fe
  | 6, 16 => 0xcfbc7155cfa7cbebcf994254cf8c6f5dcf8169decf1bb415cf186d1ecec7ee0ccec1f621ceacb151ce78dda4ce644780ce604b23ce4cef78ce39edb7ce06e075ce00fe19cd70b1c9cd26ff85ccea7723ccabd54acc9e6aa1cc598657cc1e70f6cc0061bfcbb892a9cb6a769ccb58071bcb4742dccb41e915cb3ab3dccad6f8dcca6af4efc9eb81a2c9c0c485c9aa06e1c9a11586c9890522c9702bb0c91589c7c8cd3a06c8a63997c84ff1fec83b95c5c7573f68c74c31f4c74223e5c71b613cc7031957c6e09a84c6912979c6400c0fc62a954ec5de2460c5778226c573acb3c53e5dffc4f84ef9c4e2d387c4d8f69ac4cafcfac4bbb931c4abe846c4822f0e
  | 6, 17 => 0xded08da7deaa817fde20fffbdda470b8dd462786dd2a46a1dd1e109edcc20605dcba60e5dcadea1cdc3ec8d7dc1f46e4dc179f3ddc1127dedbe06c38dbcd1d99db312576dadf9f98daa6a48ada814efcda6520afda4cc335da4ae079d9ebfdafd9b46e59d7f4e241d7b11757d797aa59d716e291d6b68496d658ad8ed6524316d620cca7d60f57f3d5c8ab90d5a47930d59f3171d59e56b2d57447b0d55ba823d5522739d4d1b38dd47f6a74d46ed2a2d4157bc3d3b81ef5d2a75815d299b25bd2990741d278ccd9d26749dfd2555ac5d1ff0ae5d1c5a1a2d1ad0b6cd1a51e2fd1793065d16289c8d1401e4ad12fc961d09da2d2d097bdcdd04e5bc4cfd82b8b
  | 6, 18 => 0xec70d2daebf04543ebeb02a1eb98ed2beb4b9c34eb1a9f27eb185cf8eb0e8ebbeac5d53dea667b91ea213204ea1c8760e994ea8ce92f85eae8afa549e87f2fd2e876bf98e85c76ace848b8b0e8122c65e7dfbdece7c7aa71e7b0bb57e7491f5ae6fc12ede6d12609e6a9ccf4e69e5c32e691c71be68a060ee689dab5e634dc25e5fce525e5c4b5a3e5a1f0c9e542b54ae53c6fd6e53ad6e8e50c93d4e4e52aa1e4a1c2f4e4514970e44f7f28e3f69acae39955eee387d923e36b4ef4e3435aa1e23c15bbe22d262ae22238c8e1b3ec35e105bbd9e0fab65ae0da14c2e08b6078e03711c7e02ef0fadff22a20dfda47cddfcd501ddfa4d10bdf4fc0d4df37e7e8
  | 6, 19 => 0xf6eaac63f6b92ab4f692b891f6929f93f685e050f6768589f675e2cff661cf80f615496af5efddebf5a67af9f5a4a97bf5a438ecf548701df53c409df52af12ff5096424f50626c5f4f88401f4de5840f4c58588f4c47380f4b7de46f49d0d12f4993da2f482629af3a7362bf37f8b85f342f4abf339d2adf32d38b1f2f0e84df2daf15df2637c39f24c59b8f23d92dff21d4766f1b05e43f1701c09f1224bbaf0c0b60beff1c513efb3f4dbef97af03ef43a6fbef2a65e7ef286ef3eef5ec6ceebf7402eeb73f32eea1d81cee70be08ee4e2838ee14ead4ee052298eda9ca0beda58e6fed8e5467ed886f62ed86180bed2150faed0524dfeccca446ec8faf72
  | 6, 20 => 0xff2c14f1feea9c79fee322fffee229b8febd504afeab0eacfe8511c5fdf66d6efdc7e35ffdaa3a20fd93ab53fd7d98b7fd76ecabfd005a90fce2dbb5fca4f3f1fc91dc7efc7e157cfc539f13fc446331fc4189b4fc19805ffbfe2d2bfbfacaa2fb33aef0fb12faeefac9741efac83c33fac729cafabac9b5faba10cbfa8464e1fa27d491fa0ec233f9cea60df9b2867bf99e9bb1f97dbb61f912d93ef91148fff9102696f8edbfa8f8ae7a8af89681caf8674b99f85db49af8560209f7e5a090f7df2ea0f7d63f89f797561ff77ca577f746ea8bf71b7702
  | 7, 0 => 0x95537f909476028093090f108d4ef4208bd92c0086df8bb08359101080ba27907cb813407c4e97b077ff064075d40f7074e33b2071ebcc6070b6e2706c708c20692b77706675ff6062c153d0618503a060fc95905b7309a05a82a2b05a7c763055c8b64053be41f0532d2370529ce7f0523a06c04fa9ca604fa6d9d04dbe27c04cd92c7042b32e2041cbc31040897420407e4e403f5a31803ebf0ec034cf78d02ef67e502e42d5302c4fbd302ac58aa028e4848026a0104021f224601c289d901ae1d8b0195105a015f401001387c5e011a117a00eb96d100d1a74d00bcc889009978f5008bcadd006e5459003983bb002470700022e4f5001611440010041b
  | 7, 1 => 0x11ac3450119bc962119a20571173e9ba112ec5f510fecef410fafe6d10c9a57610b47c75108dfb00108cbea21082e40b107ac06410703d1a1067de2d101cf3100ffd599a0fd8b3870fd2311f0fcdc10e0fb14d190f52683d0f4449ac0f32cd070f2eef5e0eee80ce0eeac9300e99da0a0e6d86130e5684bd0e499dbe0e0062720da846db0d7a66490d6a41550d5532d80d52fdb80d3c03aa0d39b4950d2ccb870cf9ba7d0c8fcf4b0c7ffea00c36437c0c1865500bd00f4f0b997fef0b84a54b0b7562550b70e1e80b56d81a0b2d9dd90afaed940ae4e73e0accf95f0a5bb0380a5667000a2fbad00a1c88f409e2a35309ca1cde09931192098a34cd097f4255
  | 7, 2 => 0x1daf8ff81d5b97f41d1e25bd1cf35bee1ceeaed11cbc6c011c6ef0421c6686f61c3bc0021bf318101bde7d8b1bb5a1481ba9074c1b6b542a1a939d131a7337fe1a0397ba19f58fc019af0e961990580c198525b4196c97d41929eff61907eea118dc236618c482f9189a8125181b6ec817ec8ed517e0543f17919cb61767ef901714a0de16f8c3a6164cdf491635ced61601e6a615ebf2fa1586e4e015653d6815613a26155737d014f105b114c64409149a4ea1146dd6781425a52613fda56313f3fba013e93766136560ac1357233a133bd655133a4d0c1305faff12ed65f812d4145e12935df612819f6112766d091227f09d120d46c71205153611f4b161
  | 7, 3 => 0x26c045b626b561142688703d263a34c826057a5825fd7cc625d07e9b257d5d36257d279f255eaa502549209624be376824bc32c924b3998824a1a6b2244c07b2242a6dfc24224f352405f5cc2403499023fb2fc423efb9852346b737233607432308cf9f22ed363622e9b868225d60d4222383cc21f3ea32218ea7d9218a645621677a512112506520e3556c20d1d0a420a9da7420a83bda209e1b16208b8a772059c65c205964222036d48f1ff874121fec7aff1fc819cc1f99b2961f76f96f1f49e7111f3b6d031f0fd3db1f020d2d1ed593121eb4212a1eb1f0a11ea10e2e1e91e6ab1e8931f11e82e74f1e6839451e2e0ffd1e0807f01de8e6291dd0a1b9
  | 7, 4 => 0x31b6f59e317bab92316e3c873165962f311656bb310bb04a31003e0330fab30230f3040e30efd47d30da716d30d3ff1530b655e030a37091306a22ed304ed915302c87ea302a0ae32faa7f832fa75c792f840f8b2f7e3c242f3d7c162f244e602eb3210d2e73ac012e65c3952e4de0952e1f778a2e19b6e22dd5e4112dba570b2d903f452d81375d2d7eac952d2059702cc994be2cb1ad842ca651be2c621bba2c0d41422c002f4b2bf0eb492b32a9b92b18b8892b08aee72afbe5a92a6bb0532a5af2ea2a556fe2290ba1ff28e13c0c28e07b2128d581f5283c9c4b282ec36b282e0aca2791efa127604ea0275e600b275a473d274c61cd2726dd4726c65b7f
  | 7, 5 => 0x3aa0418d3a906e1c3a72e4773a70e42a3a6372fa3a5731083a4c49893a46f6ad3a34dc6539efa32739df606639b36bea39a5cdfd3944bdf93935d5823933b0923929bb1a3923c93639049e3638f9c94538f9c63438c5ae4938a5f1d33899b8e1387cf532385f279f380d240237f945f937d6f3e7379ff89337655348372e116b36e6415536c90eb036aa318836a875f7368109a13675d7493653d2a9362670f83620a03035a3ba783592eb5735747c40356e0b5e34ea9d8534e5d90834a7e73e34824e4b345c4899344ceb5d341c5d5033f8b6f933945ad233757d2e337026a63326806b32dcac8932a1c46d32681bf43217679231dd625d31cae27131bc8ad8
  | 7, 6 => 0x44cb9f1544c9180e4486734944656a0c4441613e44242da64420251d43e3fd0e43bdd24743b89a5d436f320742c9bb7042a5c7fd429bb6704280a2d3426dd93442496c59423d3c4e4224a1e64223217241e6977c41b837f041b7690441a44b1d40fbfef940e06b1a40d9ec8640be667a408d53e240496947400008423fdde7cb3f8c9eb13f6527fd3f5fe5233f36e8fe3ecb0bdd3e9bf4f73e9a40983e2a98cc3e12c7723e0301fa3dfa8de33dacda423d98ed6f3d964f053d68e4823d4cb9023d3c97f43d32a8933cc314d03cbbf3fa3c8345b73c5fea2a3c3ea6853c394efb3bfbc27a3bec5ddb3bd513b03bc75aa43b97b0ca3b4a71cb3b02a7df3acee277
  | 7, 7 => 0x4e24e1914e0a361e4df656554deb64974db44aab4d950f414d27686c4cc3be474cadf95a4c980e0e4c8db5434c3facc74c2e2dab4c2ce2ab4c2b61184c0485f24bfbcd8a4b979ccf4b8f344c4b4480574b0721694afc44e04aee95694ac781234abab18c4aac3dc34a993d914a810e024a7deab24a55ee204a2231e44a04c69849ca78f449b6faac498e89f24971e1ec495c4e394904d4694902b95548fdf2d7489e7dbe489636af4887d5014869a69c4819470e47ef23c547cbf930479792e1475821f24746217747224d9e46f3f1d6468a51ce464f4da14623f110461f31944616d43645e87e6b45e42abb4597e229457ce1024566e4914512459e44e31715
  | 7, 8 => 0x55f1982d55ca845455ca4cb155ac70c5556da6c755676c7a553dfa355539a68b54fc527354f26e4e54f23c235478803b542a9fec542533df5424883753eb878953dc75bd53b79f14539e25065369589f53400374532d5e12530af06452c9be7452b710ef529decf752946c0d528d190e5271f78f52652dd552368d015216696552083abf51db4f1a51d54e5151ccfdab51c0a90d518ce16f518c5e8351750ba65142489f512202ac51001be150fabb2750f4e59f50d9319f50bdb0b6509cfade505fc9a2505da39b5047ce895036bec64ff4b2674f968dac4f5833024f2d83864f0a25424f0819274ef588884edbdb8e4eabf50f4eabb3414e5a8cf94e40162e
  | 7, 9 => 0x5e6b51f15e4644e35e3446a55e31b8b85dc5933f5db8f9435d97f1e35d915def5d6ed9405d2b433d5d068fe35cd1d3785ca38f0a5c999de75c31f5785c1389b15c0853915bd98c4f5b7c89cb5b791fcb5b3983f85b33ec8a5b22d3925b1b4a615b15ccd75af399815af33ad65acd4a505aca5d735ab8a9c85a4e17235a1effc559b7ce7359b62679599bd1b9594c9aea5916f36a58fabdf658cb110658c8e82958acce97589f243d589b9a1a5874c9ef58543af75811d89d58039e4a57f655b757d412c657a0789d57712c1d57378c3857258dfa56f6b12e56dc16c956d1a6d056b371c356aa4098567c05d55668c364565a3d77563e867f5624ee3c55f7ea89
  | 7, 10 => 0x664606fd659ebb80656ea09e655534b0652df3b5650c780064ef0a7e64def77464bdd0ba64a6aa8e6456de42644ca8766412895e63d8096f63ccff8763b6134d63ae5c0963a5592a639e99d0639ad294638fb5e1636680266322425c630785cb62f5e94062e1c29b629b960b628c736e627a6e8d626c61f96245d479623465e06208660961f432cb61e2833e61d9161e61c7627361b265a1617a36ee616dfee3613212d3611e7923611e602560d357356092d946608f820d6061a65e605ea918605c2bfe60072bb0600403e25fe54eea5fced2ec5fbad6525faa2c4f5f83829a5f66e6445f59a4cd5f4dc8b15f3f94835f16df6a5ebdbe075ebaaa545e926192
  | 7, 11 => 0x6dcdbbae6dc9e3346d2896db6d0bd7a06d043ea96cdf4af96cb4bf456ca5bfe46c8db9b86c873f416c845e516c6caabb6c6767be6c66891b6c6660156c5806e86c42b8326c3d6c836bf497796bcc8d236b9ca6a46b5844706b3602b36b2e73e26aefe1a56adad7966ad963c86ac5e7666ac0491a6aa7ef636a8d10a46a75398c6a6c21046a6356dd6a53c40869c9e54d69b46fdc69b06abd69716f0569548d24694152886936cf3e68e057d568ddca6368cdc736689eda76684fbf59684d7b0767fdd7ab67fcab5667e20fe067bd3c876793ee466782891a676e9c476712e3796702d39666fa36b566e34aed66c925b066c0728d6695e67466704cbc6661719b
  | 7, 12 => 0x7787b70776eef22276d0a7e176af784d769e818c768c834e768b955476695383762fdcec7607a4ff760329bf76010ff075a44cc975a2edc7758c4baf75885984754e913975300ff774fa993574f44fdf74e62b98748db0127480d24774391d8f7438a398743129e873ff5c9c73aa892e739446207376c8257357c9947319f25872bc21e472ab5f4f72a38d9d7217b1227210290f71949101716d67677147cec7712f594d710fb16271082891710533a270a7275b709ad9b2708db2d5708d1f837086eda0707381e27050cc06703567c26fec830e6fd9346f6fa28b5f6f987e2f6f8e9e8c6f43ea976f309df76ecaacfc6eb17b956e9fdaee6e3433cd6e036888
  | 7, 13 => 0x80a1645e8080677680803d4d806943d18026e0c48015343d8012f3f17fcb0c4b7fb81bdb7f821f9d7f7cb5047f64161b7f491f307f223dd27ec9c7b37eb814087e960f687e7062897e6fdc217e64dbab7e5eb0787e2ed4767e2a12b67e1ad5ed7e151cff7dbe3d907da917f67d8070f97d4f5f387d4a061c7d3b9cc07d3586167d1d729b7d1c28e07d1299d67d0f3df37cf100207ccd8da77c18d8f47bff951e7be78f457bdfce387bd3c1477b8acdea7b36f6787afac6a87aa9aad87a831aff7a5716df79fca01379f15f8f79c469a4793e036278fd66b378ecff3a788c2ff578816219786dfc59784cf58a782718a178249e1f77ff6aae77f91bf477dbdffd
  | 7, 14 => 0x8a34206a8a304b448a224c2889f2d53c89dcda8889b668d38964e1e3893c1e81891c294589167a0e8912711b88fcfe5588e78e81888b0dc688505af78844bfb7880cb50987eb04ca87e29fff87b698fb87a221e28782d64e8776fe658759260287465dba8744881887276c6e86f88a5686e43acc86dc7d5786c5e43386c147c7865fd91e86453eb98574e55285539e72853e2c9c848eec4d845b963e844d2e45844bb49683bb235683b377ea83ac4283838cae8a8366508483342b9b8327919f82e41c9182de378c82771924826594638232e66482226c708212276681dbb5a881af10cc8167be34815abce68148e4e98146daf58130b74080ec66a580abe6ee
  | 7, 15 => 0x92bd2e2e92baeec8927a6ffc92646ea3925becf9924771119238a3df9231eb739204a45e91ecb7d991e1923691d3dda691b41eab9174dd869125b9c390fb4b279063d3a4901bf673901a2815900e35ef8ff3586c8facd3798f648a5d8f5565b78f46575b8ef463db8ed8dd848ed88acd8ed340a08ecc8e8d8ec7b0ec8eb6e2ca8ea5679a8e5910f58e49b0f18e4874848e29d7d78e26e5f78d9ebf6c8d9225708d7e646a8d137d818cfc5fa38cf0a16a8ce4dcad8cdd34a38c839dfd8c5fd6378c3afb688c2c48f78c13567c8be58ad68be51f988bbc70aa8ba50d7f8b290a9a8b226ac38b1c15538af30aa38aa2abe88a962e7d8a6f105b8a655e318a3c37ca
  | 7, 16 => 0x9c6d66999c14133a9bccf3b19b9a956b9b7fce489b6f9ad19b65def89b345e369b12e5259aee5c629aeb76b19ab8455a9a867ea89a84bbe69a58a6249a43ff869a3d974f9a2873fa9a05b94e99ffef8899e092e2996b7d0299428cac9941b91699179fc8990ffb6b98a20661987437cd9836ef269826774798018a2497e4107297cc68919771c12e974998829747c874967c8c2e96603ea3964c72dd95dce18f95cdd5a6956cd1a795572d2f954c1bfa95225003950f3526950921ee94df5e0294c496b294ad78179481e98694412ab3941590a793d89eaf939314a6938d5b47938b73e293810ddf9377c5fd934c3598934130199309a0c392fb6e8992d17210
  | 7, 17 => 0xa573b270a50c6ccda5048c1aa4f374cfa4b7b929a463c125a455c670a3f96815a3f6d802a3de747da3b167d1a3a7b9afa383d1a0a37df0daa31a0fd1a307e057a2e3ac9ea2d8c486a2d4e431a2cd854fa2ad26aea2abd7d4a2a80778a29f09e9a293f09fa2813232a27497a3a26c1df5a21667e8a214873fa1de28c2a1c13325a1937491a18ed7a9a1741457a105edc1a0fdb8f1a0c6aa12a0a97e27a098813da01eb416a01843349fb4079d9f75beff9f67cab99f2debc79ef723339ed629319eada8c49eab00239e99c5e79e672afb9e56811f9e33d4ec9db5d5779daa7bcd9da9a9399d8276e99d78660b9d3e8f329d17e9199ce503cd9cd4d4749cca99f0
  | 7, 18 => 0xaf451055af22a460aedd696eaeb5b1dbae49084eae43e66cae414461ae407e80ae293b4eae2434e6ae1bfba2ae16ce58adb0dd5dad433354acebc603acd6670dac8c31a1ac8550d0ac68218bac2a5629abea6f0aabd8c14bab94a992ab647f1bab584893ab4e691bab49c28aab0171e0ab00b1adaadcfb89aad28419aa82d705aa36d687aa25f412aa0b2f28a9bbc6a1a9a0569fa9801ee4a9744f92a91f84bea9172f8fa8cc5a0fa85bc329a80cc6e8a804e02ca79b69aca778c454a73b78c7a7352dc1a7250e10a715035ca70aed3fa6fefc75a6e510fba6e386d1a6d49e51a6ae2eeea6964205a6768364a61a7f4aa5f20077a5c60544a5c41042a57ee11f
  | 7, 19 => 0xb827c90ab7dac45cb7a8f6efb7984b7bb780781fb7794bf6b777303db765a26ab73d5cbeb6fad8c9b6fa6d05b6f2a7d9b6ba5908b6af85aab657f013b645a547b62871f1b60d03f7b5e54624b5d347e6b5ba7b25b52ab44db502db71b4faa8f3b4ef7ac0b4c69b10b49eb14fb46b6fb3b438c1c8b3fa7eaeb3728077b369edcbb3156a73b313de72b301dfb8b2debb51b2d2edcbb2ab853ab29c2d66b27d87b3b26263ddb247dec4b2457902b23ccd8fb1ecab20b19e29acb1918fb0b13ad2fab1200722b0e446edb08e6291b085131bb04425c4b025e83ab0135a7fb00e5d1eafec201eafebb45aafe9653dafbbda67afb701eaaf7e5c2daf552038af470c66
  | 7, 20 => 0xc442d85bc42e1a94c413c02bc3dd718cc3a85e1ec368bb42c3499464c313423bc2a65918c27935c8c18ca6fbc13d5ef2c13d0596c112fb3ac0e46e0dc0c020cbc06ea26fc03ddbb7c0250ef6c0014fefbff35442bfec7c48bfc965babfad3a07bfa287cabf894475bf851e63bf654938bf3d3bf9bf2d6492bf0d5617befb649ebeab9042be9812f9bd78731bbcd904bbbcb830debc878051bc7ca571bc4e049dbbf07120bbecc5edbbce6b82bbc616cabb8e6e19bb742655bb623255bb2d697cbae2b179ba7dee50ba6a1964ba3e134fb9cd3fe6b9a82248b91f90c3b8b4c543b8ad8c6db89bc33ab893cf1fb881a6f5b87a8bcab8610c11b83fcee3b82ebfcd
  | 7, 21 => 0xce56da0ece4aed5fce317d5acdef35bdcdd100f8cdb04a42cd1efd67cd10a458ccffafb3ccbf29a0ccb29ddfcc4c6a16cc1fd388cb959f7ccb877e07cb7d8f0bcb7c3922cb76685acb69ce5ecb3fb69fcb349801cb14e67bcaf0ddccca802be9ca546425c9f3d846c9e8e892c9d81675c97ce336c9791836c95b1a9dc92d580ec928a34fc8ec8936c8ba62e1c89c9934c86fcb15c8691d83c85530b0c84bbe41c82cb416c8148c60c7e4a5b2c7dab651c7aaaf4fc78b844fc77476b7c769445fc7334468c7020cedc67e5ad2c67c718fc673f56fc66b8835c6459ca7c6303997c62abf24c5c2adb8c5b863fac59dd157c5545aadc5333cdfc46975e9c45b15b3
  | 7, 22 => 0xd73241fad7023ebed6e7a459d6d828a2d6bfd06ed698d3ddd697a97cd671e46bd66ede3dd60e0d7ed5fe0fffd5a576d8d59f3171d57fac65d51f7162d51552b6d4fdfbded4dfb9a3d4847d5bd47a2f42d466f399d42e0e53d4244a37d3eb1e9ad3eac63ed3d2c29fd342f70ad2e4209ed2b65212d2a6e32cd28c47b6d24d8852d248728ed21b65e2d1f61820d1f4f67fd1c6eaa5d1a51e2fd1816841d1793065d16ca0bed158b6cdd12a5b15d10ba971d0f86a60d0eb3043d0d31777d0c92ac9d0b980b8d09297b6d036d7eed02c02fdd02b3136d01b2153cfd82b8bcfb93b24cfb6afd6cf96ebf8cf531572cf011618cef97211ce6c81c8ce644780ce604b23
  | 7, 23 => 0xe068b406e05ce993e04d6edde0448e40e043c6e3dffb863ddffb16f0dff6760ddfec86acdfabb64adf8942cadf85cadedf81a140df604d6adf5a4996df0dbf14ded18057de9849e3de8ede08de7f0b8bde7d5890de5a11f7de498400de165839ddab454add8b140bdd06e3d7dcfb68a8dcc9e4eedcadea1cdc93395fdc8e32f7dc79f60adc56894adc53f17ddc240b61dc1f46e4dbc31d8bdb96031edb73afb5db6fd9b3db5b64bfdb5079e6db451188db3dab48db1db9b8dac692e0da46e11dda36c061da161a65d9c9b650d9799befd971458ed967f682d95bb36bd95b6233d93d87e6d88225c5d877f384d85c64d4d825c4b2d7fb9027d7f17e9ad77e4e07
  | 7, 24 => 0xe7baf5ffe77177a8e75621b1e749b073e741aba5e70ff086e6fb3f57e6e489dbe6d3c175e6c8900fe6c7ab20e6c57e21e67125ffe65bb776e62b425de61c5f1fe5f81236e5dd3acbe59d96b3e593a752e58c86f0e55cbfe8e54e6e14e53c6fd6e53126b1e50cd6afe5086cfce502a835e4db98e8e4ae95b3e4927b7fe45de151e44ce475e4247936e3f69acae3e78c6ee3dc344fe3bdf28ce364a704e35521e4e335bed4e31177c2e30daae8e2dce0b0e2cbffe1e2b96760e2a87334e2a3a791e291fc44e23c15bbe20740e4e1f35799e1c39079e191d67de19067f4e183f5d5e1812942e144c5dfe12a643fe1028565e0f26467e0dc783ce0a9b7dee0a3faea
  | 7, 25 => 0xf168a8b4f165d328f1358fcdf09b91cef07522b8f04f03a7f0471cebefdaafc1efb0ea66efafc2ddefa703a7ef901e62ef8bcdfbef7db586ef55a438ef0690bfeeb4623aeea663e9ee9542c7ee803053ee60f2f9ee5cbc09ee28865dee07bedcee064d01edf34286edde6371edde2a89edc3c90cedaa0321ed2ee0bfed0fcc39ec6e369fec4c7958ec4191a9ec20b13cebfea1f0ebf3a490ebda2091ebd032e7ebbd167bebb11d6beb944ea9eb4c0913eb2a7523eb222eefeb1dc141ea9a6fcaea817e26ea5edef2ea2ee938ea036fe4e9b06a39e9a37503e99bcc88e94e2dbee8d9c676e85a7ff3e8391ceae818fb10e7f43df2e7e7ce24e7e5d496e7e58ada
  | 7, 26 => 0xfa244db7fa00f519f99e9bb1f9985f69f983ac7ef983276ef9611aa0f914bcf6f9131598f8cfc7b4f8bf77a1f8a778f9f895c760f855973ef848f742f82e5cddf82aba96f806508ff7f28f48f7e23b98f7c43d1bf7bdb557f795dc06f7771c07f7568747f713d73ff6f4ac3ff6d37512f6c1cf77f6b5bc52f690dbe6f670f085f66b780df66671a5f64f4555f644b462f615496af5f58260f5b85124f59d2898f582842ff56e4c46f5303f75f5255c6af4cb7685f4a6bcb5f469dc77f3ea4ca2f3b985bbf31f3848f318ff3cf2c96c14f2b6ecdff25261f5f2372064f2257fe9f221363bf20da6d0f2091ed0f1fe0360f1f95734f1de31ecf1d06b38f18e4e24
  | 7, 27 => 0xffaa18f5ff945926ff844943ff57afedff537c00ff3d1588fef3e63efebfc87dfeb52632fe8c9768fe5df694fe534461fe3a97effe24198cfe236c5afe1584a5fdfcb7e4fdf36211fdf0164bfd93ab53fd88ea39fd3ce5b2fd2c9a48fd03f230fce56d7afca0da56fc8bca0cfc37fc8cfc133cf4fc0ef661fbd7670bfba33aaefb88fb78fb50f6a5fb50720bfb31eed1fb2f82bafb2abd33fb10699bfad792e2
  | 8, 0 => 0x225227cd2238b79e2232fccd21f40ce01f28e87e1eaec2be1d43fbd41d42c60e1d291e511d0c61251cc1ea541c3bd1d81c1a73291b9b06e31ae554351a93f4c61a6beff41a51558f1a28899f19e4b47719b15e681867ad14180f157b179ba5681723715416ed244d169ead1315d62fa01568bc1b147805fc14755aa7141f8fdd140ddc3213b478a2126ac74e122bc8a911c9fc5910eee49c10dfc44d108cbea2107ac0640fff73020de1f81f0d7a66490d2c2e290cd4669f0bedd9ed0be24b780b8bbf6b0b5d6d290af1fed60a4a180909d69a710907828d0801277905e2e7ad04e466b60499b2c1031fab5e025a06d301dd076b01737d880122554d00f26ece
  | 8, 1 => 0x479da6ee479295b94716cec646f3f1d646e757da463a0f1745d1eda14541e84844aae86244333198438a01154307780a42de074341e4c4534140373440fd5c89409f8ab43ff1a89f3fd89f2f3eca17bc3eb72f933d628f123ce83b323c8ae61d3c394efb3bcc4b8e3a4a87f93a2919be3a1aa6c2387f886f376a4f6936fa74a836aa157736209e15356e0b5e34bd92e333dbc03533ac494933833edf335495453263f9b831c32ec330797d6f30452eee3044248c2f55b7b22f21b87a2ea7d59d2c9d909e2c8995d12ad2a9b42ac299d1292e66d92900b4f72781934226c74c06268e2ccc259565192563fe1925029ba324f1d90e249d63ef2492319722d42c94
  | 8, 2 => 0x78ba6f2e75a33707759045d8745985b373e927a173d320ba73a4843a71e9018971e3fb2171cfbe346f1f7e7a6d7b8cdc6cd46e566bee9c076bc4a6676afb3f026aeac5db6a75398c69da45856983d67d694152886940e6c4679e3ab867712e0c6640f86d6580f960652df3b564ede01564d6e24c64a8dd9c63d8096f630363cc626c61f961759bb2608a602b606aaea55f938c875ed2ab605daaf8da5bc1505f5b7badac59bf3e1358bcfd2355da718055c46a995593a3e1552f3dc754bb116253fb90b353d9ee5052d41b9452652dd5509cfade4fc5f4ae4f4e6d214f2308104cfebf194cd640494cccf8674c50a0f34c1021324bba97004b29101049e52408
  | 8, 3 => 0xa3bd12ada3ac4ce7a16e2d7aa0c6aa12a08ce91fa039bc459ee8d9bc9e86591b9ddb52d89d717a869bce994c9b87d20b9a7f96a99a31aaa69972845b9941b91697e410729790a9e0977c745d94ffe11f94ea21509492ddb293a06ffc936b4ccf90dec3a290c13cd3902d5b0c8faa1b9f8f95124e8ef463db8ed4acb68e6a85208e349d828dbf9f568d8425078cac4f718c27a7848c0b847c8b9a7c8c8b4b4a8a8ac1d32889941c6688a3b6dc881c49d68726336286ac8c4884fccbd184d2c17583b31a7d83490ab08319913682fc9636812fe8bb810644fc8077f7197db0481d7c3a52057b9abeb87b3302f57af98ef17a92380079930e21797a4160794886ac
  | 8, 4 => 0xcbcb9f73c9d81675c972257ac87c4895c7abb727c70cbdc8c6dc9e7ac66c1ee5c5825014c52d073fc4d9d7b5c3753fb4c33bcbb0c3101f35c2d474bfc18ac36bc1522335c060a091bfd6d0e9bfb0bb14bd880469bd4946fdbca229f7bb553d6fbb32f41dbab4727aba11faf3b9a45e1db978175fb96ac126b9653685b940c30cb93140c9b7b328feb7794bf6b750509fb6e02c80b5e0fc76b535655eb4659c05b3c7f7b0b399a266b1f1f8aeb19e29acb1838f47b141b29aaf99e6ccaf8e44b8ae9fb3e9adb8d1c0ad7136f2aba7945faaea7c7eaabb0592a99d0106a9536d8da8fc3611a8aceb64a85bc329a77db8c7a5938a8ba57263d1a558841ea3efa234
  | 8, 5 => 0xfa1398e4f99e9bb1f85d4df5f8350b36f7af6be0f7a272fef779aaaaf687dafdf38a0ecff2084b3af071128beda087bdec9f0221ec7b5624ec31def3eb2014dbeb0c2808eac36ef1ea483678e8f3ed30e7ea3437e7baf5ffe78c552be7311744e72b167be62388c3e45de151e44b50b2e3412cc1e260d469e2182b15e1edd638e183f5d5df0b1436de53bb01dd44ebefdd21c15adc9be9a1db27b5cbdabcacbbd9f67adfd963f390d7cf11d9d7c3a15ed7a6873cd6fa1347d676da41d6494dafd6363344d533aff5d3f99519d358ca24d304bc80d2eeb599d20f18d0cff609b7cfa211b3ce904c00ce1b7673cdef810bcd52d7cdcca5cfb7cc3c097fcbd6d1cb
  | 8, 6 => 0xff89d50dff0a3806fdf4a2a0fcc46471fc68aba3fc1eeddafa359d84fa34bf9e
  | 9, 0 => 0xfe971ab2f92dd199ee12c54de5f2c308d43a869fc02871debc1d1430ba47a138b749d50ab03b1c5fa5d0888ea0e187958f8b65ae8061f03262a89ff75d017f5146d9577144efaef63ef2c9303e51fe3b3d084ce7358f846f242a74e00ee8d64b
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc3c3c3c3c3c3c3c3ffaa0000ffaa0000f0f0f0f0f0f0f0f0cccccccc33333333fff00000ff000000f0f0f0f00f0f0f0fccccccccccccccccaaaaaaaaaaaaaaaa
  | 0, 1 => 0x333333333333333300000000f0f0f0f00303030333333333ffab0303ffab0303ffffffff03030303ffff0000ffff0000ff00ff00ff00ff00ffffffff00000000
  | 0, 2 => 0xfffa0000fffa0000f0a0f0a0f0a0f0a0ffff0000ffaa0000ffaaffaa00000000f0f0f0f0f0a0f0a0f0f0f0f00000000055555555555555550f0f0f0f0f0f0f0f
  | 0, 3 => 0xfffa0000ffaa0000bbbbbbbbbbbbbbbbfff00000ffc00000fcfcfcfcfcfcfcfcf0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c00303030303030303fffafffa00000000
  | 0, 4 => 0xf0f0f0fffffffffffff0303ffff0303ababababababababfff00000ffa00000ffffffff0c0c0c0cffeeffee00000000ffe00000ffe00000e0e0e0e0e0e0e0e0
  | 0, 5 => 0xfffffffff0f0f0f00000ffff0000ffffffaaffaaffaaffaaffab0000ffab0000000000000f0f0f0f1111111111111111ffffffff0f0f0f0f0f0f0f0f0f5f0f5f
  | 0, 6 => 0xf0f5f0f5f0f5f0f5ffffffff0f0a0f0af0e0f0e0f0a0f0a0fcfcfcfccccccccca8a8a8a8a8a8a8a8fffa0000ff000000fefefefefefefefefca80000fca80000
  | 0, 7 => 0xf0f0f0ff0f0f0f00f5a0f5a0f5a0f5af3f3f3f333333333eeeeeeeeeeeeeeee0f1f0f1f0f1f0f1ff0e0f0e0f0e0f0e0fcfcfcfc0000000000000000fcfcfcfc
  | 0, 8 => 0xffe0ffe000000000e1e1e1e1e1e1e1e1eeeeeeee11111111fcecfcecfcecfcecffffffff00050005ffea0000ffea000000000000fffffffffafafafa00000000
  | 0, 9 => 0xffffffffcccccccccccccccc00000000fffffffff0a0f0a0ffbb0000ffaa0000ffaaffaaf0a0f0a0c3c3c3c3333333331e1e1e1e1e1e1e1efcfc0000fcfc0000
  | 0, 10 => 0xffaa0302ffaa0302fff00000ffe00000f0e0f0e0000000000f0e0f0e0f0e0f0efff0fff0ff00ff000f0f0f0f000000000000000033333333ffc3ffc3ffc3ffc3
  | 0, 11 => 0xfffafffa0f5f0f5f0f5f0f5f0f0a0f0a0f0a0f0af0f1f0f1f0f1f0f1cfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0f0f0f0f0f0a0f0af0a5f0a5f0a5f0a5
  | 0, 12 => 0xff00ff33ff00ff33ffaaffaa0055005500000000ffeeffeef0f0f0f0f0e0f0e0ff03ff03ff03ff03f0f0f0f0f0f5f0f5ffffffff00110011cc99cc99cc99cc99
  | 0, 13 => 0xf0f0e0e0f0f0e0effeeffeeffeeffeecc88cc88cc88cc88000f000f003f003fefefefefefefefeffff0fff0ffa0ffa000000000ffaaffaafffafffaffaaffaa
  | 0, 14 => 0xfefefefe000f000f00ff00fffafafafafafafafa00000000fffff0f0ffffffffc0c0c0c0fefe0000fefe00000f0f0000fffff0f000000000cccccccc
  | 0, 15 => 0xf0f0f0f0fcfcfcfcffe0ffe0ffe0ffe0ffffaaaaf0f0a0a0fffcfffcffccffccffff0000ffff03035454545454545454fff0fff0ffc0ffc0fca8fca8fca8fca8
  | 1, 0 => 0xffff0055ffff0055ffffffff05050505ffaaffaaffaaf0a0f0f5f0f5000000000055005500550055fffffcfc00000000ccddccddccddccdd0044004400440044
  | 1, 1 => 0xffeaffea00000000f0f0f0f0f0f0a0a0ccc8ccc8ccc8ccc8f1f1f1f100000000ffc0ffc0ffc0ffc0fffff0f000000000fcf8fcf8fcf8fcf80f0f5f5f0f0f5f5f
  | 1, 2 => 0x3030303030303030ff30ff30ff00ff00ffff0044ffff0044ff33ff33ff00ff00ffafffafffafffafffff0101ffff0101fffafffafffafffaffeaffeaffeaffea
  | 1, 3 => 0xf1f1f1f1f0f0f0f0f0f5f0f500550055ffaaffaaffaacc88ccccccccfffffffffcfcfcfcf0f0f0f0ffff0000fcfc00001f1f1f1f1f1f1f1fffc0ffc0ff00ff00
  | 1, 4 => 0xffee0000ffee0000fffafffaff00ff00f0f0c0c0f0f0c0c0fefefefeeeeeeeeeffff0050ffff00500005000500050005ffaac080ffaac0800000fcfc0000fcfc
  | 1, 5 => 0xf0f0e0e0f0f0e0e0f0f0e0e000000000ffffffff0f0f0c0c0050005000500050ffeeffeeccccccccf0f0ffff00000f0f0303030313131313ffffffffffaaffaa
  | 1, 6 => 0xfffff0f00f0f0000f0f0f0f0ffffffff0f0f0f0f0f0f0000fcfcfcfcecececec000f000f005f005f0e0e0e0e0e0e0e0effffeeee00000000ffff0000ffffc0c0
  | 1, 7 => 0xffbbffbbffaaffaaffffffff0e0e0e0efffafffaf0f0f0f0afafafafafafafafff00ff00ff03ff03fefefefe00000000fefefefeccccccccffff0000ffff0055
  | 1, 8 => 0xff00ff00ff00ff55cccccccccc88cc88aaeeaaeeaaeeaaeeffc8ffc8ffc8ffc80055005000550050ff01ff01ff01ff01f3f3f3f3f0f0f0f03322332233223322
  | 1, 9 => 0x5050505ffffffff0f0f0f0f3f3f3f3fffaaffaacc88cc88ffffffff00000303ff00ff55ff00ff55f0f0f0f0f0f00000f0f0f0f0a0a0a0a0ff00ff3fff00ff3f
  | 1, 10 => 0xffffffffcfcfcfcfcccccccc0c0c0c0cffffffffffc0ffc0ffc0ffc000000000fffffafa00000000fcfcececfcfcececffaaf0a0ffaaf0a0fcfcfcfc0c0c0c0c
  | 1, 11 => 0xc0c0c0cfcfcfcfcff00ff30ff00ff300011001100110011ffffffff01010101ffff0005ffff0005ffffffff00550055003f003f003f003fffffffff00000f0f
  | 1, 12 => 0xff00fffcff00fffcff00ff05ff00ff050c0c0c0cccccccccaaaaaaaafafafafaffaaffafffaaffaff0f0a0a0f0f0a0a0101010101010101000000000ffffeeee
  | 1, 13 => 0xff00ff11ff00ff11aaaaa8a8aaaaa8a80055005500000000fffffffffcfcfcfcfffafffaffc8ffc80101010111111111ffffffffcc88cc88ff00ff00ff00ff33
  | 1, 14 => 0xaaaaaaaaababababff00ff03ff00ff0300cc00cc00ff00ffaaaaaaaabbbbbbbb0f0f1f1f0f0f1f1fff00ff0fff00ff0fffffffff33333333fff0fff0ffe0ffe0
  | 1, 15 => 0xfafafafaf0f0f0a0f0f0f0a00055337700553377ffaa0f0affaa0f0aaabbaabbaabbaabb001f001f001f001f0015001500150015f0f0f0f0e0e0e0e0
  | 2, 0 => 0xfefe0000fefef0f0f1f1f0f0f1f1fffafffaffeaffeaffabffabffabffab0101010133333333aaaaaaaaeaeaeaea0000fffa0000fffaff00ff00ff00ffff
  | 2, 1 => 0xffffffff00001111fffffffff0f0a0a000000000f3f3f3f3ff00ff00ff00ff0ffffefffefffefffeeeeeeeee0000000000000000111111110000000000550055
  | 2, 2 => 0xccccccccc0c0c0c00000ffaa0000ffaaf1f1f1f1f1f1f1f1ffff0f0fffff0f0f0f0f0a0a0f0f0a0affaf0000ffaf000003030303ffffffffaafaaafaaafaaafa
  | 2, 3 => 0x5000500550055ffffffff0f0f0a0aff11ff11ff00ff00ffff0055ffff00000f0f0f0f0f0f0a0a5555555554545454ffff0000ffc00000f0f0f0e0f0f0f0e0
  | 2, 4 => 0xffff0000ffaaff00ff50ff00ff50ff33ff33ff22ff22f0f0e0e0f0f0a0a0aabfaabfaabfaabfffeeffeeffaaffaaff00ff00ff00fff0aaaaababaaaaabab
  | 2, 5 => 0xfffffcfcaaafaaafaaafaaafffaaffaaffaa0000eaeaeaeaeaeaeaeaaaaabbbbaaaabbbbf0f0f0f0f0f0e0e0f0f0f5f5f0f0f5f500000f0fffffffff
  | 2, 6 => 0xccccccccfcfcfcfc00000000c0c0c0c00f0f0f0f0a0a0a0afbfbfbfb333333330357035703570357f1f1f1f111111111ffffffffeeeeeeee030303030f0f0f0f
  | 2, 7 => 0x3333333300000000babababababababaffff0000fefe00000000ffee0000ffeef0f0f0f0f0f0f5f5ffaaffbbffaaffbb00000000fffffafaffaacc88ffaacc88
  | 2, 8 => 0xffaaffaafca8fca8c0d5c0d5c0d5c0d5ababababbbbbbbbbcfcfcfcf0f0f0f0f0f0f0c0c0f0f0c0cffffffff00000505ffff0011ffff00110f0f0f0f0c0c0c0c
  | 2, 9 => 0xbbbbbbbbaaaaaaaa00550f5f00550f5fffffffff11111111111111110000000000540054005400540055004400550044aaaaaaaaa8a8a8a8ffffffffffeeffee
  | 2, 10 => 0xc0c0c0c000000000aaffaaffaaaaaaaa0f0f0f0f0f0f5f5f0101010101010101ffff1111ffff0000f0f0f0f0f0f0f0a05555545455555454ff00ff00ffc0ffc0
  | 2, 11 => 0xffff0000fcfcf3f3f3f303030303ffffaaaa00000000ffaafca8ffaafca8fff0fff0000000000a0a0a0afafafafafafafafa0a0a0a0afffffffffffafffa
  | 2, 12 => 0xfffffffffffff0f0fffffcfcf0f0f0f0ffffffffaaaaaaaaffffcfcfffffcfcff5f5f5f505050505ffc0aa80ffc0aa800c0c0c0cfffffffffbfbfbfbbbbbbbbb
  | 2, 13 => 0xffffffffffff0000fafafafaaaaaaaaaffffffffffffccccffffccccffff000000000000ffffaaaacccc8888cccc8888ffffeeeeffffeeeeccccc0c0ccccc0c0
  | 2, 14 => 0x3333333333330000ffff0000ffff33330000303000003030ffffaaaaffffaaaaffffffeeffffffeeeeeeeeeee0e0e0e0ffff0c0cffff0c0cfffffcfcfffffcfc
  | 2, 15 => 0x333300003333eeeee0e0eeeee0e0ffff0f0f00000000ffffccccffffccccfefefefef0f0f0f0fffff0f0fffff0f000000f0f00000f0fffff0000ffffffff
  | 3, 0 => 0xcccccccccccc0000fcfca8a8fcfca8a8000000000000ffffc8c8c8c8c8c8c8c8ffffcccc000000003333303033333030aaaaaaaaffffffffffffeeeeffff0000
  | 3, 1 => 0xf0f00000f0f0f0f0000000000000f0f0fffff0f0ffff00000000111100001111ffff0000ffff0f0ffffff0f0ccccc0c03333333330303030ffff3030ffff3030
  | 3, 2 => 0xffff0505ffff05053232323232323232ffffffffafafafaffffff0a0fffff0a0fffffffffafafafa00000000ffffccccffffffff303030300000505000005050
  | 3, 3 => 0x5050505050505050000555500005555ffffeaeaffffeaeaffffffffeaeaeaeaffffc0c0ffffc0c0ffffffffffffffaaffffffffe0e0e0e00000000005050505
  | 3, 4 => 0x3333ffffafafffffafafcccccccc88888888fffffafaffffaaaafffffafafffffafafffffcfccccccccca0a0a0a0f0f0f0f03333222233332222
  | 3, 5 => 0xffffe0e0ffffe0e0ffffffc0ffffffc0fffffefefffffefe0000000000005555ffff3333ffff0000cfcfcfcfccccccccffff0000fffff0f00000000055555555
  | 3, 6 => 0x3f3f00003f3fc0c0c0c0f0f0f0f0cccccccccfcfcfcfffff1111ffff1111f0f0f0f0f0f0c0c0fffffcfcffffccccfafafafaeaeaeaea00000000eeeeeeee
  | 3, 7 => 0xcfcfcfcf000000001515151515151515ffff0f0fffff0000ffffffffffff0f0f3030303000000000333333332222222200000000505050500000000003030303
  | 3, 8 => 0xfffffffff0f0c0c0ccccddddccccddddfcfcfcfcfcfcccccfefefefefafafafafffff0f0ffffa0a0cccc0000cccccccccccccfcfcccccfcfffffccccf0f0c0c0
  | 3, 9 => 0x5500000055cccc0c0ccccc0c0cffffeeeeffffaaaa000000003f3f3f3fafafafaf00000000c0c0c0c0ccccccccfffffffffefefefeffffffffffffaaaa
  | 3, 10 => 0xfffff0f0ffffc0c0aeaeaeaeaeaeaeae0000000030303030ffffffffffffeeeefffffffffffffafa88888888cccccccceeeeeeeeeeee0000eeeeeeeeaaaaaaaa
  | 3, 11 => 0xfffffafaf0f0f0f00f0f3f3f0f0f3f3fcdcdcdcdcdcdcdcdfafafafafafaaaaa0000000000000f0fffffcc88ffffcc88ffffeeeeccccccccffffffaaffffffaa
  | 3, 12 => 0xf0f0f3f3f0f0f3f3ffffffff00003333ffffaaaacccc8888cccccc88cccccc88ffffffaaffff0000f0f0f0f0f3f3f3f3ffff0000ffffccccfafaeaeafafaeaea
  | 3, 13 => 0xfafafafac8c8c8c8aaaaafafaaaaafaf000003030000030300000505000005058c8c8c8c8c8c8c8cfffffcfcfffff0f0fffffffafffffffaffffffffffffc0c0
  | 3, 14 => 0xffffffff00005555afafafafaaaaaaaafafac8c8fafac8c8aaaaaaaaafafafafaaaaaaaaeeeeeeeefffffffffffffcfc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x300802004040180e00403014080040180802004
  | 5, 0, 0 => 0x408438200028600c160080143e120080020a08018143c0050407402000828200c1c0d801410060d00032a06090001e1050c05c2c0100282c0c050080142a140980400a03090042210503014000f0728200605000354100c0280400a0b050240e005
  | 5, 0, 1 => 0x40285a0700282058050089540c120080056a030e048340050400c0a001528a4060100041414090100422a08030040028501814000f13a8204c09038014100a048804aa0810804001050304c2401002820480100041446060280400a220300400105
  | 5, 0, 2 => 0x30dc240100282038300d001406120080020a3603004001050181402000728200c3500801406340900020a080181402335040c80a0007a82042311000141030028001ea2f01848000f50407c26010028240a04000b941006098001ea0600800200e5
  | 5, 0, 3 => 0x3058020013a8203a051e001414090100400a08018001e10501814240006a8200c01000ed40c340905800a0a048d0040050b8482c0100281838390d001410210280054a29030140200503048740100280c02001384140c39028001ea060280400385
  | 5, 0, 4 => 0x218180a01002820843a0080141009038005ca061c80400105030001e1020a8c880050003d414090003c7ea0805004003e50400c2601002828120400041410061e81400a03028483c005040c80200082828121203801410061d0001ea081800400105
  | 5, 0, 5 => 0x40740a0108a82012480380148e21028f000a32200040010504028124600280c0a12008cd43006028001ea0a048148a0050a01826010028a40c120080143e130900400a08031103400501814000f20a8182601001054142d0100400a0302848002a5
  | 5, 0, 6 => 0x40180a0006a92c0c120080141202008005ca0a048149400510814243c00280c261200801444061d00400a2903014000f5030f40a120028600c0100041406120003c20a061d004004151181802000828200c3400041406010004082a080502400495
  | 5, 0, 7 => 0x1481802002928180a4e0014540c1c0906800a08051400e005278189c000828a40c010004140c050003c4ea4d0304802005041300a0007a820063c000414101d0e06c00a0309004002b50f8482c0100281824160003d41409010001ea0a0481c00415
  | 5, 0, 8 => 0x408478000828200c010016540c05008001ca061a04800105050240a0408a8203e050003d45e06090001ea0805160020051480c0a01002820ae050080141056028f000a0801814220f5030e8aa010028201409038cd4100600800a8a0a2980802005
  | 5, 0, 9 => 0x304802002f2818240100175410420080020a03090f0001050401826010028200c5c00801442051e00082a080b84c020050407c02000828180a1200035410030084420a3603014020050400c7a050028200c5b0016940c010009c20a060900400105
  | 5, 0, 10 => 0x4018c801002818381a001054101d028001ea080518c0e00501814241107a82812021e00141006028044aa080318802005308180a01002820061c0d0014100a0298000a08050240e11504028120712a8180a010017d414091c81c00a290184802005
  | 5, 0, 11 => 0x31e814240050401874010028285a0502001410030080020a0810814000f5051980a0100282048050003d410171d00400a06028040065514818000f0828880c050003d410031a00020a1f02848000f5
  | 6, 0, 0 => 0x582812051e0018000a04804003f5050240a01001c581006028040070604028123c001bd80c0509004da006148242401000b98106e03014da00604028121c0d8cd8100a02804006c6040281205358958106a1201402006040180a01001a58100a0486866196051a0241600801814670280400416
  | 6, 0, 1 => 0x40240a013d0b98107902804002e604120f0050080181409028f00077604028a63d028018100602804005d6050142400079d985a05008004e2e6040c8ea050080180006008002041504028dc6d00041800322001402005050240200081d18e60a048702400604024e4050003d8100a318001e106
  | 6, 0, 2 => 0x52100a010020d85e0a048001e276050600a010020d9040a048040010617820060500801814091a014000e61482812120003d89e08050240a7a6040280a8100201810063c01402006040180a0100179814093f804000e6041f80a01000b98fa0a0484802006041f00605008018107b0481402006
  | 6, 0, 3 => 0x20140903801412392400400106050243812100018148b028487800604024e41c0d001814091a0480010604028f001000419140a0480422106040540a010020d8100a44858020060502424010022190e2d028480200604028123d0004190c0902804002e6040290a050080189a0a1684802006
  | 6, 0, 4 => 0x48142411078b985206028040010605024680013841810092400422106278b40c05270018109204814780060402812053d03d922180301402006052411e05008018100a3c814000f6050251c12008018522d03014020060a8b40a01001058100a0b0051a006050b40a000789d8140946014002a6
  | 6, 0, 5 => 0x40180a0100039810950280400836278285a4e0004180008030d00a0050000c0a010010550c0a04814000f614828122000801814091c814022561482812050f0018520a16804001060402928050883d810060e0040010604029163a0080181093030040010604028a601088418100a3f014000f6
  | 6, 0, 6 => 0x40246800080b9810260481402336050253800081c1810064d81402006058281200078418109a04814000f604028123100265810060900400106148240211080b98520a16804005260526024010004181006028001e976050b40a4e001458142d0e04834006050240200138418149602848000f6
  | 6, 0, 7 => 0x118240200080b98100a508140200604814020050105814910b00400416168182416008018100a04870347a6041a00a01000b98100a04a7c002a6040285a01001518000302848000f5178b42401000b9810090e080002e60422c0a3c000b985e060280400416052780a12008018100a4e81402006
  | 6, 0, 8 => 0x421c5a050003d8520a048441e1060514c243c0004194e2d0284802006040294c050003d8102604814780060402812a5008cd8140952048001060428c0a010020d8100a0b00400a260522c02000810580605090f00200605024381a0890581409090f0002b60414c0601000418142d1d15402006
  | 6, 0, 9 => 0x42ac0c05008018109a04870340060b8b40a12008018100a34014000f6051b80a6d0010585e0a16848000f6040b4381a000b9814091e000200e605025540500801814631c81402006040740a1b008018140952804000e6040281205002a5810030e01402006540200c1300801800180301402005
  | 6, 0, 10 => 0x169200a12008018140957ab802006148281205000a98100a028f00076614828a612008018100a338147800604029203a0080195a0a048040010604028260136801810093900400106040180a01002b185a061a01424006050243601000398100a318140211604028128e0003d8100a3181402256
  | 6, 0, 11 => 0x40280a01002cd8520a0480400b26050247a05001058100a1680400596050b40a01000398123902804662e65882812af0080185209028001e2e645028121c0d0018142d1a04800106050480200081d981240028001e2e6048f40a12000b981409028004e0d6580240a0100039814370900400836
  | 6, 0, 12 => 0x1482812b6008018520a0280400836049200a010890581239028f0002e604028fc1c100018520a0480400b56050246212100018a60509004222e6050b424010004185a06028040027604028a61c0d0018100924014027a60402916340280180c050900400106051e00a0100105810095a014002e6
  | 6, 0, 13 => 0x4028f2010004181009028001a2e604029760500801814095d014000f6050240a01198e1864752001402006030700a0100105814090287800276051b84405368018142d008004e106278280a4e0020d8100a04ae40010604029220100179810b816814020060481402111703996e0a0480400106
  | 6, 0, 14 => 0x514c0a120883d81409028f000386040180a0007b0181026048001e106040297e050003d80c050900434006050255e0100105810a716814000f65f02812051e0018100a3f00400106048480211080b9810bd03014020060402812013d0418100a04879781060502472051983d8100a1696c005a6
  | 6, 0, 15 => 0x40246220000b9814091c8680019604028125b002c981006028058c0061b0285a05008019140a16814000f604018026d000418520a0481402336040285a0500b158101716814000f6050240a1107839814c42001402006040292016008018100a0280400c360402984051e0018140960848000f6
  | 6, 1, 0 => 0xc24010004145e0a04848000d60502594c9008018102d24014000f605025741c0d0018100a048684a1960402990050080181409090441e106040298e0500801814120b00400836042681201000419620a04814000f60502438390d8018160a04814021160002006051e0014160a0481402256
  | 6, 1, 1 => 0x4024e4200080185e2d0304802006050b40a120003581006028001e106040246272100018100a22014da00604028a63400041810090e1204000605024782000039814cb0284802006040240a0119a818100a04870361160502438390d0cd8520a04814780060400c6805008018100a0486822196
  | 6, 1, 2 => 0x4029163c00041814096800400106040840a3c100018100a2980400106040249001000418520a0496c005a6050240a0007b3d8dc0602848020060421c5a01000418100a0487000ce6040240a3c002818100a5300400106043340c05008018106803014020062980c0a120003d9980a0481402006
  | 6, 1, 3 => 0x402812d20d001812050003c4e2e6053440a12008018004f030149c005040292005008018148b0284802116118281205008458100a34004001060402812af000a9800290301402005050d00a120020d8100a0481c001961782812120f0018100a0481408006040180a8100801814090280054276
  | 6, 1, 4 => 0x436c5a05008018520900800202e66d0200c05008018100a3186800196049000200080b9814050900400d96040b40c1c0d00181409028f00074605828c605008019b00a04814780066b82812d6000419aa0a6a0140200604028120500895810090883c202e66982812050003d8102d0e12034006
  | 6, 1, 5 => 0x48149c001714592206028480200604870241a000b981239240140233604028fc31100018100a1684c02006050240a04001458100a029b400dd60514c7a05090018100a169700200605014020013a0d89e0927000202e66e02812051e00181006028001e416040180a1300801814a620014000f6
  | 6, 1, 6 => 0x1780c0a120080189e060284802006000182416008014000a0480802005050240a01003818140902804f4416050240a010037d9500a0a04c02006048f00010171058100a6f01402006051e40a01001058520900800a42e6040180a01000658f8030284802006050b42401001758520a04b2402006
  | 6, 1, 7 => 0x4029c60500801814091c8046610604024e405000a984c091c8140200605024681271001814095d0040010614828120007841814c40284802006048e490051e00181409200001e106050247a12000418100a65814000f60422c0a01088b98142d09004005e6051f80a01001058100a048143ce16
  | 6, 1, 8 => 0x40545a13008018106e03014000f604028c6050080180c05009b4004160429c5a01000418142d02804005f604028a60500035810260481402116040981205008958100500801b22e60402812b400041810e70280400a0604029cc05008018140909004222b60502468050039581409028f1c8416
  | 6, 1, 9 => 0x4502812050f00185e09090001e2e6450285a0100041800061a01424005748200c05008018100602804002b60405c5a01000418140900844200e6041a80a01000b98100a7401402006040500c050003d814091c8f000106178281212000a98145309004221061482812000794980c0509004000f6
  | 6, 1, 10 => 0x168142400078b98102d240040010605024245b001698100a028042276604028ce05008458520a45814020060522c8005008019620a04804001060002042051e0014c20a168140200604029d6050080181409710040027604028120008035814095c90000106040281205003a98100a68814000f6
  | 6, 1, 11 => 0x4028d4050003d8d00509004002e60414c06051e0018100a04a9402ee605828121a0006589e0a04b58001061782824010020d90e2d02804004166d0280a01003b58123409000202e6040285a6200801810c402804002e6040249020008019d80a048e43400604028a6050f001810870280400836
  | 6, 1, 12 => 0x4098c6050080181409470040041604028dc05468019e20a048d00a0062980c2401000418109103014000f604029e0051e0018100a1681402256540202e0500801814090e08000416000180a010009d4148b028f00041604029de0500801814091a00020416048140200170398100a3f014002a6
  | 6, 1, 13 => 0x4029ec05008018124802848000f6040280a0007bd58061c0284802006040292801000418100a0481478f46040281201003cd810060080020526048e40a01088b9812050883c5c416048480200080b98522d00800202e66c029e405008018442d02804002e6278200c050003d814090080020cf6
  | 6, 1, 14 => 0x5014243c001d9814a62000400106040280a01003e58100a04804006f60514c0a000789d810060086800106040285a64008018142d0e0680041604028121c7c0018100a0481402f76050240a0007839810092d800b42e6051a00a120003d9a60a048040010604028381a0020d812010009c202e6
  | 6, 1, 15 => 0x40280a3c003e981003028040010604028121c0d8018520a2980400106148249001000419140a04814002a60502472050883d8142d02804006560502462ba1000181409090001e106148285a00078418142216814000f604018b60100041810060080020416050240a01088e18160a0481402006
  | 6, 2, 0 => 0x50b424fe008018121c240483400604028a605000a9810a70280400836040180200081698107e1081478006040292213008018100a0280400fd6040249005000a9810061b814020060002006050084541409028040077604029f801000418100a1681402fb605024000f138418520a0484878006
  | 6, 2, 1 => 0x40285a3a008018100a3c8147800604028120008395810170280400836048140200173fd814090e068000e60414c0a00078b994e2d0280400416040180a3a00801814f20284802006760200c05008018520a0481402116040299601000419140a68814020060514c38120d0018148b1a01424006
  | 6, 2, 2 => 0x41200a010020d8102d0280401016050240a0006905810030280434006040240a0108a81814090e0e434116050240a3c72039814092700020516041b80c01000418100a80014000f6048142400068b982e2d0280400416040540a0136801812390280400a06450280a010020d8002f0304802005
  | 6, 2, 3 => 0x200c1c0d0014100a04814010360405c0a16008018140902804003f6050240a0007bfd85a05008005c0e604029a20100041810260486800196169200a01001058100a4580422106050240a01810398148b0280400276040500c01000418109a048140233605898120500801810920481402006
  | 6, 2, 4 => 0x402813061e0018100a04880001960000c0a121e0014100a048143425604814241e000b9814090280422746168480200080b99b00a0481402116030140200081058100a8281402006040280200083658109a04814780060407060050080185e0a29848000f6050247a05000358100a8201402256
  | 6, 2, 5 => 0x514c681200041810910300400106050b40a000783985a0602848000f6050240b0a0042581006028040108604028d4010004181009028f001076040180200081758063402848020060402812052d895814091a048002b60400c0a120003d8140918880004161129c5a0500801814095d014002a6
  | 6, 2, 6 => 0x40281201198418100a048140e00604029e4050003d810260481402006050b42400078418100a048f40a116340180a12008018160a16814020060402a1805008018140909004002b60480422101710589e080300400106050e4f005008018145302804000e60442c0c05008018124802804000e6
  | 6, 2, 7 => 0x40280a018820d8460a048f000106050240200138ad8100a1687036006048e49005008458145309004001068782812051e0018100a048c5f000687028121200801812480900400106040180a01001458100a16868001960f8b40a120080180c050086800416040298801000418140900800210d6
  | 6, 2, 8 => 0x17829161200801811140480401136050240a1200895814181685802006044485a010004181409028001f1160401802000784181453008004e106052400a12008018140900800200e6030707205008018522d0300400106110b40c05008018149402848000f6051a02401000419620a04814002a6
  | 6, 2, 9 => 0x278200605008018102d0003c202e6178281201000fd8100a370e8da006040191205008018120509000542e6050b42612008018460a16814020060532c0a01001058100a04c5400e16050240401000ad814091c8042210605024220f081058520a0487800106050885a010004185209028f0002e6
  | 6, 2, 10 => 0x40240a01128b9814d10280400416450281200078418100a8000400106040285a01000a18148b02804224167602812128b80181053018140211605024381a004458109002804002e6042500a00078b985a050900401166370180a010010581006028051a0060414c0200080b9810091a014222e6
  | 6, 2, 11 => 0x402812010046d81009240001e1065f0281205008018100a04814031a6044651605008018140500801b24160502424000783980c0500800827060518c0a12008018145302848000d62782014090289580a1200801062e60400c0a010003d80c050080082696040285b18008018100a488e802006
  | 6, 2, 12 => 0x14828123402801814090284800ea60502424af1e0018100a8e814002a645029e4050080181409028483c2a6041a03e0500801814090003c4e0e6051f88e051e0018102d09804002e604029840500801814090280400386044700a010020d814090080020ff6000200634028014100a298001e106
  | 6, 2, 13 => 0x40280a010047d90e05090040083605014240007a0d8dc220301402006050142401089d981003090040010614828120015041810261681402006488180a010010585a0602804000e60402812051283d8121c0d0005c416540542805008018142d09004002b68f0281205008018140909000200d6
  | 6, 2, 14 => 0x2980c0a121e0018140910004000e6042545a0500801814c40280400416050240a1e000398142d00800200e6148281205008018100a048140320616818240100041810060280400a2614824000f080b9814120b004da006048142401198b989e0602804004160514c0a120f0019140a4581402006
  | 6, 2, 15 => 0x3014020007905814091c814027a6040240a01002818520a0080020836050880a010020d8100a3404c0200605024241e000418100a2984c02006044880c05008018100a04815dc0f60502480050040d8106302804002e6040180a1b008018100a1684c000f60402a4205008018520a0484802116
  | 6, 3, 0 => 0x3014020020839814090080021116540180a12008019a60a04b8802006278203a05008018100a04c9002006040840a20008018100a0487034256050240a121983d8100a3c81402116040240a1e150b9812051e0004e2e61482812ca008018100a0280646006148200c05008018102d028001f166
  | 6, 3, 1 => 0x50240a0007ca1814910c058020060401888050080181414028040108616814000f171059b00a048140200605024b6002d1058100a31814000f6040b40a010049d8100a82014020060402a4c050080197c0a048f00010604014000f418b9810a316814020060402a4a050003d812720284878006
  | 6, 3, 2 => 0x50240a121e0798109a048140211601814240100041814099484802006040243c00080b98100a048700e0066e028120500801814090e06c240061b0285a01000418100a1b80400ac605024241a000658100a168d402006148281201198418100a0487034ee60502424e20003d85a3902804002e6
  | 6, 3, 3 => 0x180a120003d4142d0280400386050b46e12008018104202cb002006040240a33078b98520a048f0001060421c0a0007a0d8520a04a94020060514c0a12000a98140902801ca0e6040182416008018100a04808020060402812051e4ad814090e048343360000c0a12008454100a04ca878006
  | 6, 3, 4 => 0x50246839000418140902804012f6050b4243a00801812050003c5c0e60514c0a00079058100a16814032e6049200a00079058100a3187034006050242400083958100a96814000f604028f005008018520a0486c02006050b472050003d8102d030001e106298142400078b98140902800540e6
  | 6, 3, 5 => 0x17824243c000b9810060280400dd6050242401004c1812120003c202e60424c0c05008018100a048d0221060181424010d0018160902804002e6050240027083958001f028480200504024900500895810900301402006050242400150418520a048f000526051f80a121e001814090e0e440006
  | 6, 3, 6 => 0x4024381a198b98100a028f000d96040552205008019500803014000f6040240a3c0f0b98140500801060e60301424010020d814091c8040010604029200100041810090e06c002e6118281201088418100a4a0001e106000a40c0100041400220301402005148285a0500801810090d000322e6
  | 6, 3, 7 => 0x502424010044d8160a04814000f6050240b37004d98520a048040135604870901a001058520902804222e6040b40a0100281814120080020836040b40c1300801814099a1000a006040280a01004cd8142d0e0e4340060402812af008018100a048044a10604028133202801a620902c28002e6
  | 6, 3, 8 => 0x4028133b00801814090280802006458142401000b98460902804002e604024002a080b98107e028f0002e6040285a01000ed8124802848023360402a740500801815380284802006050240a01004e58102d1d004002e6053c80a01001058100a374e00a006050b468120b00189e0902938222e6
  | 6, 3, 9 => 0x50247a050904581006028001f3f6049200a121e0018102d00800211660418c9005008018142d02804007460402812059f0a98113d04814780066c0285a05008018100a7801402006041a00605008018102d02804013c6050240a0119839814091a13800106030142416008018100a04805dc106
  | 6, 3, 10 => 0x5024243c0004181141168140200604028c601000418520a0480401406040040010418b98160a0487034006041e43a05008018100a168e8000f6040280a0162a0d810033a81402006050240a3c000398142d0b004002760514c24e200801814090900466106130240a12008018520a04814220f6
  | 6, 3, 11 => 0x402812050883585a39240140200604028121e1504181006028001e8360502478001384181467028480200604018024e000418520a048d024006040285a3d028018520a048f040006050240200084a1814091c814000d6048143c001710595a0a048140200604028f21c0d80185a01000405c416
  | 6, 3, 12 => 0x2780c0a120080181009008cc202e60412c0c05008018108700800208360414c0a3c000b98100a3c8d00a00604028000f0820d8520a0484802006040280a01003e981212008005c2b61482916010004185a061c81402006168180a00079058100952014002e6000180a010003941006028062e006
  | 6, 3, 13 => 0x218285a050080181201000405c0e60514c0200081058124800800204160402490051983d8100a96804001060402a70050003d8520a0480400276050b47201000418100a45814002a6050b4000f081058a61200800202e6048d00a12088b9810061a01402006000182401000414107e1081402006
  | 6, 3, 14 => 0x4028126b002c981409090001e2b6178281202008018100a028068c006040281205a2801814090951002006040281205009e98100a048143cbc61482812010050d814900280400416052500a00079058100a3c81402006040180a160003da840a04814020062980c0a12008458100a8001478006
  | 6, 3, 15 => 0x40240a01a48b981453090001e106a40200c05008018100a34058020060402812051e39181205008444e2e6430281205008018100a048cc1e106058249005008018102604814000f60402812051e4f98102d1a014002e6050240a01129058140902938000d60402a8e05008018060509004000f6
  | 6, 4, 0 => 0x50b42601001058100a02804014b6040280a01005298d01f0284802006040180a010025d814090003c200e604024e43c00041810090e120360060402826010020d9500803004001060502438128b80182a2d02848020060000c6805090014100924068001960429c5a3a008018100a49804005d6
  | 6, 4, 1 => 0x1681402008b1058520a048f000b26040281306008018140509004011f6040280a00079d99501402804002e65882812af1e00189e0a04c280010604ae80a3c000b9810050080107166040280a01005398160a04804001060402438480d0cd81205000a85c416a68281205005318140957ab878006
  | 6, 4, 2 => 0x514c2612008018302d02804002e6040b40c3a008018100a7901478006055400a0100039a620a04c2800106040281205a78a989a08030140200604098121c0d00180003028040027504028123c0f0418100a04816920f6040240a010041d8140902c2800516040285a440d00181409028441e276
  | 6, 4, 3 => 0x5025a0050080181205008005c38627828124e08841812050900400a0605244241600801814630280400416051a0261200801814091c814002a604028120500d458148b02804000e6178180a12008018108716814020061482812010884180a010020c5c416000200c0007841412ba3901478006
  | 6, 4, 4 => 0x50b4281300801814090287854416040285b52008018520a0480422526148285a12008018140902938225160522c2401000418460a048040010604028128e00801814090e0483411604028fc3c00041a1e0a0481402006048e40a00078b99500a0a014000f6041e06005008018100a048d000106
  | 6, 4, 5 => 0x51b80a123680181205008cc5c416050e40a010020d90e050080106416148240a01000b989e0a04814080060401838050d001814050003d064160401802000820d85e0909004222e6050605a050003d8100a0487035496788281205000359ae0a04815ac006050255e3c001058115304814002a6
  | 6, 4, 6 => 0x40249001198418100a9c004001060002006050003d414090104802006040293c0500801814090f000204160514c2401000ad810910b004002e604870721a000b9800080304c02005040280a0108b658100a04880015461681802000810581409028001e386040292c050003d8101516814000f6
  | 6, 4, 7 => 0x540180a0100105814091e814002760402812a40004181003028f002006051e00a120080181009390f040006050240a33079058002f0184802005040182c01000418520a04814000f645028123c00041814091e814240060422c0200080b98109a04814034961782812120883d810090e068222e6
  | 6, 4, 8 => 0x50240a01088398000a0481408005041b80c3a0080180c1c0284802006040240a0007a818100a48858000f6050246812088418106e029b4002e6049200a1200845810060280400c06178200c050003d81026048040010605024381a000e18100a298f000106049c80a3c0010581009240f000106
  | 6, 4, 9 => 0x40281201005558520a0487034006148247800080b981409028f03c41605024240108841814090e100340060502424af00801814099901424006040182c010d001814090e06c00416051f88e05008018100a04814000d60502434000c9058102d030d00a0060402812051e095810092401403496
  | 6, 4, 10 => 0x118285a01000418100a1d00400836040281201a484180006028001e4150502469570004181409008444e106041e00a01000b98100a02806ac836050240a00079d19b00a04814000f6040285a340004189e0a3c8149c006040280200081d98100a3380400106040247a05000b9814090e06866416
  | 6, 4, 11 => 0x148b40a01000b9ab008030140200604028c605008cd8d003028480200605024002a08105810424581402006051f80a3c001058105302804222e6050240a3c00381950140301402006050b4740100105810090e06800a06050240010729058100a0496c225a60c05c5a0500801800061c81402005
  | 6, 4, 12 => 0x4028f0050003d9140a04814220f6049200a01000e18100a80014021160c0b40c0500801814091a0f40a006051e6b6050080189e2d02938002e6050240a01005698123900800202e65402828010004189e08030700a006048001e101710581409ac8040010605025743c000419040a04814000f6
  | 6, 4, 13 => 0x50240b37001c1aba0a04a38020060500400104190597c0a048040010604028a6050883d8100924014220f6050605a0100041814091c814005160402812050d1e98100a318147800617828123d090018123924014000f60402ab8050080180c050080106416019d40a120080189e0a048e400106
  | 6, 4, 14 => 0x49200a01199058520a2981402006050240a12088359620a048f00010605026bc0500801814095b0001e0e6054e00a0100105814091c8001e106148249005008018100a1681403106050240200080e18520a16814000f6040545a0100041810060296c020060401838050003d8142d1e81424006
  | 6, 4, 15 => 0x4024903c1000185a120b004002e6040180a010020180c050b004004160402812af0003d8100a048941e10604029f80500801812a402848002e6050240a000789d91605008005c41641028121c0d00181422168e8020068f0281201000418100902804015f614828123400041810910b85802006
  | 6, 5, 0 => 0x30d00a1200801814091a01400706049200a3c001058106e53814da0060487072480d0018100602848000f6050240200085858100a04ca802006398200c05008018a605090f0002e6051e46805090018100a0e1e034006000200601000414100602804005a60405cdc050080181409b001424006
  | 6, 5, 1 => 0x50240b57000358105301814000f60402812051007980008030e802005042440c16008018100a16814000d60402438480d0458100ab10140200604028121c0026581021028f002006050b496120080181409008cc2041604029de051e00184c09028040041614828120100041812051e0005c0e6
  | 6, 5, 2 => 0x4028121b00065810090080020a06050b424160003d814090284a8a006148281201001498147e028480200604028123c003cd8140902848027a6178200c01000419d80a0486c9c0060523d160500801812121e000202e604029e40500845810902101402006051e40a120080181409b181402006
  | 6, 5, 3 => 0x5024381a0009d85a3402848002e6058281205008cd8109153814020060402868050020d852080300400106
  | 7, 0, 0 => 0x402812058500054e0a16814020020839c5e08048140211173822cc0a0481402007540285a050900400e4f050240a0100039c100a04c540a3c003d941205008005c41704028120500802a8e298a028120500801c140952014243c003800100a68814020060402438480280466e08048c40a3c000b9c1164050240a010038005e0909004002e6
  | 7, 0, 1 => 0x4098121c0280400e080487090051e001c116c050240200083820140902804016b7040285a440280400e08050240a010050dc9e0a0484802000838005a0509004002e600020140500801b2c0805024036a00041c14095d1d40a01003da4140902848020070402812010004032e0a048142401b4001c14093a9000a0007bd9c14090284802007
  | 7, 0, 2 => 0x50240a010003c1ce08b98285a0500801c10093901478010038281205090040051700020146a0280400c08050240a3cb9001c1169050255e01003822e20a0480400107040246272028f000f7041028120500801dd808050240a0007b82014090e00466107b7828136e0280400e0a2981424010003deda0a04814020020b82014099600400107
  | 7, 0, 3 => 0x502402bc0004082e00278200c05008018100a048707800083820142d090580200704028121c5280400e2f0402812050883dc120500800202e20b820148b0280400417b282812050003c82e29050240a3c00041c000a298d00a1200300010910301402006760bc14090900400e001782812120003d800080487034001735d014090938802007
  | 7, 0, 4 => 0x2490050900400c08050240200080adc5e29050240a0100382014090e06c020072782812050d93800e08bb028120500801c5e0a049000a01003800142d02848000f60402812059b80400e0a048700a1200845c5e0a04848780100382812b93a9000a0072782812058500400e0a04848020007841c100a048140200bab8001205008445c416
  | 7, 0, 5 => 0x1782014091e08000e00050240a010003981178050240a0007b8201409028f000b279882812058500400e0805024380500d25c100a04b040a0100382014050080106ac700028d0050900400c2f27828120527001e9a08050240a00153dc0140902848020070002812340900020c08050240a0007dddc100a048147800073aa0102d02804002e7
  | 7, 0, 6 => 0x17de814090900400e0a04ad80a0100039c100a1681402006eb8bc1409028f0004170502472050080020e080524c5a0500801c1409028001e1020b82014094d81478007b78285a050900400e00040180a010003d8100a048140211bcb8201409090f00010700028a605008004ec4f040240200080b9dd80805024381a00382014901681402007
  | 7, 0, 7 => 0x5024ea05008019ef7c05024720500801c100a048155e010038285a050900400837be02812050003c82e080522da80500801c000a048e40a0108b020140902a70000f704028137b0280400e00050240a11079058100a048d00a010038201205008005c5170002812120080020c00148285a01000418000a110b40a010030240a010d0005c417
  | 7, 0, 8 => 0x1482014090900400e4f05024383902801c1180050240a3c003dd014090080020417b38201409028001ef7a050b40a1200801c000a0480400270835bc100a04870340070402812051e002feea8040285a050003dc121c1c8140200173824ea0509004002e7040281201000a820e08050240a3cbf001c117d050240200083820147e028f002007
  | 7, 0, 9 => 0x402812050003f04e08bd028121c0d001c0008298140200173020140902e04000f72782014090e01422eec04268120500801da60a049d40a0100393c100a048001e107b782812050084482f6717828121200801c100a04814780084b800102d028001e2e6040243805008445ce0004028125b0016981169050240a0007b82012010003c202e7
  | 7, 0, 10 => 0x40240a12008445ce004502812050003d80008054000a01003028121c1c814000f705024ea05090001ef7a050240a0108905c100a048140225003822f80a0481402ee7050b40a120b00400e0a531d4800500801c14090e01402001c38201409008002185704028123102e1000f6dc1828120500801c100a04814000f28bc5014090284802007
  | 7, 0, 11 => 0x45c01409028001ee0004028a6050003d9d808049200a01003a281409028f002007000201248028001ec0a04814036a00105d0c08050240a01003828120500800324170502468050d84800e08050270c0500801c102d02804008317382014090296c0211704028121c028441ee08050b40a0007cfdc11140502402110838201409520d00a007
  | 7, 0, 12 => 0xa68201409028f000e08168180a0127001c14093a9000200083828121c02804664170402812a40280400e0a04816580100105c100a04814000fc4b8281205090f00010714828121c0280400e08c4028120500801c100a04814038708b8a4140902805ac007050240a125280400e0a04870800500801c000a0481402007fb0bc14091a01424007
  | 7, 0, 13 => 0x4814020017104e0e08050240a120883dc100a0487078200039cc100a0481402117b28281205008030af6f040285a050003dc14090286c2401003df0140902848780070462814090280400e080514c0a3c00801c000a04814240006b020140902804225a70402490051e00400e08ba028123402801c520a049d402000838005e0a2984802006
  | 7, 0, 14 => 0xb40c050900400c0805024623c00041ede08050251c01003820142d028062e0071482812050900400e08049d40a00078b9c102d0285802001738210e2d02804008370502438051e00082e08050b40a0007a0dc10090e0140200503820142d00938001077602014090080020e000400c0a1200801814091a014240108b8201409008027e107
  | 7, 0, 15 => 0x402812051e00318e08050b4960500801c140902848781a003822f40a298140200700020121c2406800c08c5828120500801eda08050240a3c003820142d9681402007040281205650001ee2f04028120108841c140902804004115b8bc14090280400277b282812010004082e08bd0285a050003dc100a0481478004cb800142d02804000e6
  | 7, 1, 0 => 0x45e014090080020e08050b40a160003dc1009028f00010173822280a04814000f7040281205008031ce8a050240a01b4001c100a02a04020041b93c1205008005c417b3a2814090280400e0004029e405008018000a04814241e003020142d1a01402007c6828136e0280400e00050b424010004185208050240211083822e00a0487034007
  | 7, 1, 1 => 0x6d02014050080106e0a04ae80a3c00801c000a04804221020b354100a4581402007c882014090280400e0a048c574051e001c100a048140200c83aa0102d0301402007046341409028001ee0a04814020015105c000a04814020088b02014090e014b6007050240b8f0080082e08048143601000b9c100a04814021138388c100a0480400107
  | 7, 1, 2 => 0xb382014090080020e0a04804001029105c9e0a048e40a01003820140902a94000f754020142d0080020e08ba450120500801c9e0a04814000f20be4c14092001402007a4020142d0280400e8205024380500801c5208048140200173828d0530284802007be02812010004082e08050240a0100649c1205008001e2e20b82014094e00400107
  | 7, 1, 3 => 0x205a01000405cc090e0e4900500801c1205008005c41073e34142d0284802007045a414090080020e0a04870680509001c100a621d40a01003822ba0a04814000f7040240a3c0d0005ce2905024024e00041f2a08050240200083820140900da000107040285a05008012ee0805070f00500801c1194050b40a010039cc100a048700a007
  | 7, 1, 4 => 0x4028120100040a2e083e828120500801c0029050240a3c00302812010d000204170465c14090280400e0804870900500845c14093a8140200073820140902938002a7040281201c080020e0804814780017105ee08a050240a010038201409028001f9670402812050d8001ee0a299d40a1200801c0008048143c0017302014090280054e17
  | 7, 1, 5 => 0x22814090080020c08050240a0100661c9a08050b40a0100380014090284800e560502438390080020e0a049d4240100041c1409028487820003822f514048040010705024b6010004082e00040b40c050003d9620a0481478010038a4100a04814000f70502438050900400e080502480050003dc100a048f40a120038210e0a1681402007
  | 7, 1, 6 => 0xce02014090280400e08cd8285a0500801c5e0a16814240100382014090e014400070502462400280400e00040285a00078418100a048d00a0008382014090e00422107050240a00079041ce00050240a12000a9b3408050b40a01003828121c02804002770002812341c81400d990402812051e001c100a0481402004438a414090280422107
  | 7, 1, 7 => 0x45c014090080020e08be028123402801c460a048140200083820140500938008370502402000816882e08050256c01000adc00080514c0200083020140902a3802007000240a120003c5cc000402812340284580008049200200083000140909004000e6bd228142d0280400e08ce828120500801c100a0481402330cb8001409028004ee56
  | 7, 1, 8 => 0x402812051e00032e09028487801000b9c5e0805024381a0038205a0602804008370502536390280400e08050240a1107a5dc000a04804002707300014091c814020067602812050080082e00040292005008018100a048c47820003828124002804019f7000201494028001ec0a04814240100679c100a04814021107382014790286c02007
  | 7, 1, 9 => 0x14828120500af000e0a048140200d0905c000a02848020041b0bc14090280422417045b01409028f000e0805025360500845c9e0a04814243c00382812b6028001e417000201409028044ac0805024240108841c140918814780020bdbc100a048143c007b7820142d0080020e0a049000a01c2001c100a048140200d0380014094d84802006
  | 7, 1, 10 => 0x40285b380280400e08050240a0108dfdc11a4050240a01003cc414090284878007d182812400280400e08bd02812050f001ed2b1050240a01003822f40a16804001070468814090280400e08049d40200080b9c140902848000f9fb82012051e080002e70402812340286800e00148240200080b98100a168700a1a003820142d0080020837
  | 7, 1, 11 => 0x50240a01270001cf3104028121c02801c100a04814780070b8bc109a0481402007050240a121e0001ee08168180a1600801c100a048c40a1a00382812750280400ff7040240a01d28005ce000502468052700185e08168140200173800100902800542e60402812010004226e0805024d60100041c0008050b4260100302014096500400107
  | 7, 1, 12 => 0xa414090003c20c08050b42c0100041c000a04814240119b02014090296c02007c982812050900400e08050240b3e0003dda77a050240a010038201409028f0002b7b78281205090001ee00040b40a0100459811a6050240a01003822f80a9c0140200704450120500802f2e0a048040010209c1c1009390700a0100380014090e06800416
  | 7, 1, 13 => 0x200a010020c5cc08b48281205b5001c5374050240a010038281205090062e007540285a050080082e4f040240a3c000b9c5e0a0487024010038231a0a048040010717a2814090280400fa9050240a0100105c100902804002ed43b5c100a0481402007040281205008034ee0805024ea0007841c1409090049c00083aa0100a0280400837
  | 7, 1, 14 => 0x2812050080250c2f04024900500801c002d02804002e20b02012050003e7e2e70402813aa0080020f65050240aca00801ed20a04814020020b93ee80a048149c007040285a050080180e0a04814036800105c00080518c0a01003020147c298140200717820142d028001ee2905024780100041ef40a04814240007bd9c14090280400417
  | 7, 1, 15 => 0x201409578f000c0a04814240108841c0008050240a1e153022ba0a04804001070002812051e0004ec08050240a0015531c000803014024e0030201409028001f9e704028dc2d1d00400e08050254a0100041e62080481478001738285a1c02848020072782812010004082e000502424e200801ade290502402000838bc100a2981402007
  | 7, 2, 0 => 0x502462050900400e08050243805009e9c100a048001e100cb8a6f40a0480400107be02812050900422e08050240a0007ea1c14091a014020013b820142d0b00434007040286e050080106e0805024360100041c117c0502478000838201409028001e277040240a3c0003c5cf6f040281205000a9c140902804004128b823560a04814000f7
  | 7, 2, 1 => 0x4026dc05008005ce0805024800100041c1409008001e1020b82014090280401ac704028fc051e08000e00040240a01198b9acb8d050240a01003828127f0280400417045f014670280400e000421c0a010020d8100a048f00010293820142d0280401797c98201205008005ce00040280a0007a0d8100a459d40a010038bc100a0480400107
  | 7, 2, 2 => 0x40240a018b8005ce00049200a010010589e08050249c00083800100a96814020062782014090e06c00e0a0481424010067dc000a168e40a010030201409028f001857045e814090280054e00050b40a000790580008168180200083000a60509004002e60502438050084482e2904028120100041c100900938001017380000060284802005
  | 7, 2, 3 => 0x50240a120086822e08050240a4e00145c0008050243c000835bc100a0280400837050240200081041ce080502438120d001c11ae0522c0a01003db4100a0481402117050240a1200e1000e0805024781a00041d500a168500a01003dc014090280400417046b414090280400e00048140200170398000a29814020020b02014091881440007
  | 7, 2, 4 => 0x402812050080360e084d024380500801ede0a16814020020b820123402804002e7000242401000405cc0805024785b00041c100a048f0001020b822f40a68814020070502548340284800e08168700a01000b9eb008050b40a010038281205090057800714820140900800a4f9514828120100041c14090284802004bb8235e0a0481402007
  | 7, 2, 5 => 0x45e814050080106e0a16814020041905c000a29814240007b68c1409028480200704028136e028001ee08b48281205000a9dd808050240a0119b823640a048d00a007040281201000426ae4f04028123402801c0008050240a3307b020120500844202e70402813440080020e4f040285a1c02801f2608050240a0007b8201409d881402007
  | 7, 2, 6 => 0xba02812340284800e8a05024380500801ef40a16814020020b82014098a8140200704028123c00040b4e00050240a000783981009028f2140017382812b600800204170502548050900400f6514828120500801c100a04b040a0007b80010093901478006040246205008005ce093a814020017105c00a8040180a0100364c5e0a0484802007
  | 7, 2, 7 => 0x13c140902c2800c080502468050003dc000a04848000f08302812051e004000e7040285a052d80400e08050b438050003dc100902804019f173800160a0481402006b782014090280466e08d9028120500801c5e0a048480317003bb0100a048147800704450142d0080020e0a29814243c00801c9e080502462050038205a0509004002e7
  | 7, 2, 8 => 0x40240a010d0445cf6f050240a0100039c1009189c80a010038bc100a04848000f70002014090e06c00d3104028123102801e280a04814020020b8201409028441e107040240a01c20005ce08050142c010020dc11b4050240a0015382014530e014020070002014090d00032c001782812121e0018100a048176601003e6c14090284802007
  | 7, 2, 9 => 0x40285a0500800b4e009882812058500181409200140200083820140918814000f705024ea050003c82e0004028121c0d0cd8117a050240a0119b822f80a04814220f705024243c0080020e08050b40a0100201c142d02858020020b820120500af0002e7040285a0500e1c00e080481402004b8b9c5e0a048d02401003820140902dc802007
  | 7, 2, 10 => 0x402812016b00020e4f050240a4e00041c142d1a0142401003de0140902804000e7000001006028001ea08ba02812af00801c100a16814240007bdbc14090900400107ba0281205008004ee73040285a0500801c100a048169e0007b82014090080021407bd028a6050900400e29050240a0100041c100902804222e20b82812393a81402007
  | 7, 2, 11 => 0x50240a010010470e00040285a3a00801814090e014241a003820149116858020070002014091a01400c0805024ea0500af1c004f050240a4e08b02014091a0480010704028123c1000020e08050240a0007e7dc537c050240a010038bc102d0301402007bd0281205008001ce0805024380100041ef80a049000a01003800520a0481402116
  | 7, 2, 12 => 0xd48281205008001ce08050240a01002c9c100a04815780007b820140900e9400107050240a01db00082e2f0402812050f001c5e08050b40200083de8140909004001070002916050900400c0a04815380100039c1409028f0001020b800100a0480054106040281205da80400e0004028fc051e0018140902a94020020b8a414090280400527
  | 7, 2, 13 => 0x402812b90280400e08050240a01006e1c520a04814021a00382812400280434007040281201000433ced8050240a01005e5c100a048140200dbb8201409028441e4170402812120080020e29040285a0100041c14090286c020020b8bc120509004002e7be02812051e00082e0004024000f080b985e08050244001003e34140902848000f7
  | 7, 2, 14 => 0x46201409028001ee29050240a0100105c100a370b40a6d0038201409008004e107040247801000405ce08050240a0007ee9c5314050240200083820142d02804006970402812310e06800f670402812051e001c100a048140200dcb823460a04814000f70459014090080020e00040180a010020d814091c81402000cb8bc14090280400417
  | 7, 2, 15 => 0x6b8a414090280400e000402802000820d814090e0e40a0119b820142d02804007072782014091e00020e08050240a0007eedc100a04816fc01003820140902804221970402920059600400e08050240200086a1c142d02848026d0038005a06028040041605025741c0280400e08050240a0112865c14090280702000738a414090296c02007
  | 7, 3, 0 => 0x2012480280466c08050b40a0100175c11bd050240200083800100a9c01402006178281205090001ee08048700a1a000b9c000a048143c0020b02014090280401097000285a010004082c0805024000f9f841c100a04814780028b82812051e06800417de02014090280400e080502402000850dc116c050240a0108b93c14090284802117
  | 7, 3, 1 => 0x42281409028001ee0805024780007841c100a1681402002f3823680a0481478007000200c050b00400c004502812051e00180008458140200173022e00a0481402337050243839028f000e4f04028120500d25c100a04efc0200083a18140902804019f7040281205008037ce29050240a0100169ef48a050240a0007bcc4100a048f000107
  | 7, 3, 2 => 0x45c01409028f000e0004098120500801800080514c0a3c00364c100a04804001070502468050900020e000402490051e001ade0805024000f083800140909004002b6415f014090280400e0a0481403c200105c5f74050242401003828120509004220f7040281205e080400e000402812a402801811c0050240a01003820142d3c01402007
  | 7, 3, 3 => 0x40b40c1c0280400e0816814026d000b9ef80a048d00a1200382014090280400ff704028a6340280400e000514c240100041814090280400413a3828120509004017970002812340284822c0805026dc0100041c11c3050240a010038bc520a0480400107040b438480280400e0805025a40500801c0008050240233083020140902804222b7
  | 7, 3, 4 => 0x1782012050003c5ce080524c5a0100041e9a08050240a0100382012312401402007148285a050080020e08050240a1200035c100a3181402000cb822f40a048001e1071782014090280054e4f040240a01088b9c14910c0b40a010038201409e201402007000281201000401cc08050247800082c9c100a04815380028b820140900c5c00107
  | 7, 3, 5 => 0x281205008444ec08050240aca1e001c100a168140200073dbeca0a04814000f7040b40c050900400e0a048d00a120d001c121c028480200173800100a168d00a00600020140500800ecc0004028ce05008018140902804002708382014090e080020070402812340080020e08ba028121c0d001c100a168700200083e44100a04814000f7
  | 7, 3, 6 => 0x50240a3c1000082e0805024380596001c100a16814000f4bbe9014090284802007045f014090084420e08be02812af00801c117a053c80a01003828120500b9000417040240a010883c5cf7c050240a010009dc100a04f140a0100393c14090e01424007b7820148b0280400e08050240a6b1e001c100a04814b6002d380014091a016ae006
  | 7, 3, 7 => 0x281205000a882c00000200c010004141114050240a3c003820140900844205270402812050907800e0a048147800209c1c100a168480200083820146702804017f7d1a2814090280400e2f040280a010020dc9e08050240a1107b820148b0280400d970402812050080132e0805024790a00041c100a048c4020008382812750080020417
  | 7, 3, 8 => 0x247205008005cc005402828050080180009028001e2e20b13c520a0481402007040281205008470ae000502574051e001a280a04848020008393c14092001402007050240a3c0010760e08050240a0100631c117a0522c0a01003828121200d5c00107178285a050080082e08b80281205b4001ede0a048159201003820142d4d81402007
  | 7, 3, 9 => 0x4028125b0084420e0805024021108105c12051e004002e20b820140902be078007c682812120080020e080502402004b841c100a048043411083820142d02804017f70013c14091c81400c0a04814021a0009dc100a048178c010038231a0a0481478007050240a010067882e0805024038400041c140902848b601003828121c02848000f7
  | 7, 3, 10 => 0x148281205008001ee4f040243805000b9c100a04814000fbcb823460a0480400107000280a010020c82c0a049000a010003dc14090284802002d382812315d01402007040281205528f000e2f040281205008cde624f050240a4e003aa0100a1684c0200704029226e0280400e4f050240a3c00105c000a0c0b40a01003028f8530284802007
  | 7, 3, 11 => 0x2c41409028f000c0805025680500801dd80a048e40a0100380014091c814000f6178281205008001ce08050240a1b1e001c100a558b40a010038a414090e00400107050240a0007cfc82e0a04814243c000a9c520a04805ac00083800140902804003860402928050003e7ee0a04814020020dadce60a0481424010038bc14530284802007
  | 7, 3, 12 => 0x7602014090280422fc90402812051e001c1174050251c01003f22ba0a04814020070582812050080032e08050243805000a9c520a04814020007382014091a1d40a0070402812050003f40e0a0481424000789dc100a048d00a0006b820140900844205a7e382014090280400e08050b40a01002b1e620a04814780020b822e80a2981402007
  | 7, 3, 13 => 0x1482812120080020f6f050240a0007905c100a658140200cf3826dc0509004002e704028120500bd000e0017828121200845810090296c0200173820121c028001e2e7bd22814090080020e290402812051e001c119b0502402000838281239028f002007040240a3c270005ce2f05024240100041c1409028f0000f20bd94100a0487034007
  | 7, 3, 14 => 0x50240a01e500082e0a04814780020839c142d028480200083828120127000204170502402000810456e0845028120100041c000a04814023320b020140902804000d70502572400280400e00148281205008018140902cdc020020b820142d02bf8020070402438480286800f93050240a0100105c5f7c0502424010038201409028001e527
  | 7, 3, 15 => 0x402838050080106e73040240a01000b9c1409028480200383de81409028001e4170402812050080398f9904028120500801c002f040180a01003020140900f2c00107be0285a050900400f78050240a0007905c100902804005a1738001205090f0002e6050240a018b80082e08be028dc2d02801c100a04814240015382812050908002007
  | 7, 4, 0 => 0x1782812120086800e08050240a5b0003dc142d0e014020020b820142d0280401cf7de0a414090280400e0805024381a00041c100a048079c000838239a0a04814020070445014090003c20e08048147800150b9c123402848020017380010090280400a060002014910b00400c000502438390d0018100902848000f173de814091c81402007
  | 7, 4, 1 => 0x40b40c05009b400e08050240a3ce8801eda08050b40a010038bc100900800202e70402812311000400e08052f45a0500801c140902804221020b82014090e16c00107040240bd0008005ce000402916010004181409b7014240007b82812054e0001e4170002014090e06822c0a048d00a0100105f640a048d00a1200393c14091a01424007
  | 7, 4, 2 => 0x45e8140902805dce08ba450120100041c14090280401d220bdbeca0a048040010700020146e029b400db2050240a1200801c000a0481402003a313c140902848020070036014090280400c29040240200080b9c140918814020020b820142d028001ec07be02812050084482e080501424010020dc142d02848021a00382014090280400197
  | 7, 4, 3 => 0x2782014090084420e0a04814000f20945c9e0a04814020013b820142d028058c0070514c38050900400e0a048140200cf905c1009028800200173d94100924014020070487090050900400e08050b4026d00041c100a04814036808b8281205c08001e417050246805090001ee08168140200080b9c000003014020020ad9c100a0481402117
  | 7, 4, 4 => 0x402812051e07854e0a0481402bc00105c100a04814021128b8281205008012e4171782014090003c20e0a04814021a08905ede0a04814243c003f4c100a048140200704028121c0d00082e0a0481402e400039eca08050251c01003828120500e1000417050243805008001ce08048140200171c1d140a048140200bcbcc414090284802007
  | 7, 4, 5 => 0x40285a050003c20fa3050240a0100105c140902804000f13b800100a3c014020060022814090280422c08050240a01000adfa808050240a3c003828121c1c814021171482014090003c20e0a04870240100041d140a048140200083ac6e80a0481402007000240200080b882c08050240a0100385c0029050247800083001040a0481402006
  | 7, 4, 6 => 0x40285acd0280400e08eb828120500801e1c08050240a01003820146816814020070402490050080020e080502403d600041d500805014026d003dc014091c81402007bd02812050080250e0a04814240100039c100a04814400007b8205a0500868002e704028120500803aae0805024021107841c00091c9200a010035e814090284878007
  | 7, 4, 7 => 0x200c1c0280400c0a04814020013839c117c0514c0a0100382014090938802007045c014090280422e0004028a605008458102d02804002e20b80014091a014002760002012480280422c0a04814240007a5dc146e168142401003e89140a04814020070409812050080032e08be0285a050003dc100a298140200083e8da60a0481402007
  | 7, 4, 8 => 0x988201205008005ce2f04029160500801eda4f050240a4e00380014095b004000e60013c142d0293800c4f04024384802801c000a048e4020008366c140902804004170402812310280054e08050240b8f00801c000a048001e1020b028129b02848020070402812051e002a8e00148285a0500801bb00a168142401003820142d02a0402007
  | 7, 4, 9 => 0x1482812015e00020ed3ba028120500801c1170050240a01773828120509004017f70002930050900400c08ec828120500801c14091e004001020b8281205090001fbb7148240a01000405ce000402812af008018000a04814020013b0281212008004e107b48281205090f000e8a050240a010d001c1183050240a0007bf2014090284802007
  | 7, 4, 10 => 0x40243848028001ee08050240aca00845c100a3f014400100382014090280401db72782014090e00020e00040246805000b98000a048153800383020142d028001e41704768142d0280400e08050b40a1300801ede0a04804001020b82014530280434007045a41409578f000e00040180a12008019b408050b40a01003820121c00800202e7
  | 7, 4, 11 => 0x2916050080082c4f050240a3c85001ef00a04804001020b820142d0280400197040240a0007a5c5cf310402812050003dc00082980c0a0100302812059b804000e7052445a050900400f74050240a120003dc106e16814020017382014090e014005170502438050d00082e0805027b80500801c100902804002e0738bc9e0a0484802007
  | 7, 4, 12 => 0x178240a01000b882e0805024784e00041c11a6050240200083820129b02804002e7045b0142d0280400e29050240a0007841c9e0a168142401003800142d0905802006040242401000405ce08168500a01000b9c1114050240a0108bbb0100a048162e0070002812a40284800c0a048140211209c1ef40a04804001020b820140902f7402007
  | 7, 4, 13 => 0x463414090280422ed704028120100041c100a02804da0041b828a63402848020070002812051e0001cd31050240a3c85001c1409028040041c938bc140909004000f704028a605090001ee0a04db8240100041c140902804000e9b3828129c00800204172782014094d81400e0805024b60100041c100a04870000f08380014530284878006
  | 7, 4, 14 => 0x2782812750293800e0805026f6051e001c100a048d00a3c0038001409090f000106050b40a12008001ee08051b85a050003dc002f050246812003028120509388020071482812750280400e0a16814026d00105c100a048140200ef3820140900e1c0010714dd014090080020e08050240a0007839c9e08051e40a01003822e80a6581402007
  | 7, 4, 15 => 0x280a1200800ecce9040285a0500801c140900e04001020b820142d02804002b704028123c000a820eec04028120500801c14091a04802000838210e0a028040083704760142d028001ee0805024240007841c100a168500a0007b820140902abc780073982014090080020e08050240aa500845c1608050240a0100393c14090280422417
  | 7, 5, 0 => 0x402812050080342e4f040b40a01000b9c100a02858026d003ac6f80a04814020070402813d00080020e08050256c050003dc100a04814360108bf20100a04814000f70402813e00280400e2f05024720500801c1091168140200173823be0a0481402007b28240a12008005ce0805241160500801c000a168d00a120030bc1409028001e417
  | 7, 5, 1 => 0x50240a01005e482e08050240a1e00041c100a048140200673820140902c28000f7b682812050900400e0805027c40500801c5208050240a0108b820120500938222e7000bc1409008004ec0a04814021107905fc20a04814020020b822f40a048d00a0070502438050080222e4f04268120500801c102d030140200083800520a0484802006
  | 7, 5, 2 => 0x45f0142d0080020e00040247800080b98102d02804000f173800100a3c81402006048142401000405cf8d050240a121e001c100a45814240100393d140a048140200704029222d028001ef65050240a120003dc1409028042241073820140910004001070402812051e0012ee00050b40a010009d80008050257205003028121c0280082707
  | 7, 5, 3 => 0x40285a05008030ae080502548051e001c11a9050240a01003823c60a16814020070021814090280400c08d182812e200801c102d03014021a00393c100a29814020072782012480280400e08050b4020008149c9e08050b40a0007b800100a3f01402006000240a12008445cc0a0484802bc00041c100a048040010383800100a04814027a6
  | 7, 5, 4 => 0x50246805090001ae0a04814240007841c106e538b40a01003dd014530284802007040281205710001ee08050b4021a00041c520a04814024e003e54100a04814020071482812050080056e4f05024380500105c000803014026d003594520a0480400107450281205008001ee08168180a0100105c11830502402000838243805008005c417
  | 7, 5, 5 => 0x402813290280400f7c050240a120003dc100a29814020007b82014090e01436007040285a5b0080020e08050240a1e00105c100a16804001020b800140902848220f6bd2281409028f000f74050240a0100039c100a0481434000cb8240a1200868002e70466c1409028f000e2f050240a121e001c14090e0d0720500382812343a81424007
  | 7, 5, 6 => 0x45ea28090280400e0a04814b60100105c14090e014000f20b800100a298d00a0069882014090080020f7405024240100041c100a1681403e400382014090e014343378a02812010004082f65040240a00078b9c100a04814b6000cb820140902804005170402438480080020eec04028121b00801c100a048140200c1380000030284802005
  | 7, 5, 7 => 0x5024ea05008004eeec040285a0500801eda08050240a0007b800100a5301402006040240ac9008005ce0805024380500895ede0a04814240108baa0101516814020070402812120080056e08da028120500801c100a1680400102d3820142d1b81402007b782014091e00020e0a04814240100035dd808050240a01a4b82012015e000202e7
  | 7, 5, 8 => 0x2014680280400c73050240a0100105c002f050b42401003000100a0487040006045e814091e00020e000402916051e00180008050246800083028120500800b441704028127500af020e08050240a0015041c100a2984802000838a6f80a0480400107041b85a060280400e08050b40a3a00801c0008438b40a01003000520a0480422106
  | 7, 5, 9 => 0x4028120007a5c20e08051b85a0100041c5e08048147800173823ca0a04814020070402812050080260e00118281201000418117c050240a00153800100a04a3802006040240a00078405ce0a04814780015105ef40a04814240108b8a4140900800205270402812050080312e0805024020008039c140902848000f20b8205a140301402007
  | 7, 5, 10 => 0x1482812010d00020e08050240ac90003dc100a04a6c0200083828120509006d4007f302014090280400e08ec0285a0100041c14090284802000cb820142d0a0040010704028120500cac00e084885c5a0500801c100a048700a01773f20100a04a38020070002012050883c5cc08050240200082c9c100a04af0000f083820142d6881402007
  | 7, 5, 11 => 0x20142d0e06800c2905024b60100041c520a04804001020b8009e0902938002e60502438050900466e08050256c0100041c100a02804001041b8281205094b002007045a414091e00020e0805014020041bb5c100a04f9c0a01003f20100a0480400107000a41205008005cc08050240200082d5c5e0a04804001020b800124002804002e6
  | 7, 5, 12 => 0x4028c61c0280400e00048147800171058100a04c280200083d94140902804000e7042445a060280400e08050240a0015105f78080502402000838201409028441f3f7050240a200080082e08be0280a010020ddae290502402000838285a05008002041704028120100042fee08050240a010044dc100a04814d601003820140902868002a7
  | 7, 5, 13 => 0xb282812120080020e0a04814020020ec1ece08050b40a01003800140920014000f600028123d0284800c08f48285a0500801fd008050240a010038204c0a048140200704024e4750280400e4f040b40c0500801c100a1681402008438a4140900800205a7040240a00078b882e08050b4020008175c14090e014243c003df0142d0280400417
  | 7, 5, 14 => 0x2014095a01400d6f0402812050883dc10090280400191738201405008680083727820142d0080020e08050240a0119841c11ea050240a01003bb09e0a048149c0070402a162d0280400e00050247205008cd8140902848020015b820142d02806d00070002812ba0280400c001482812050003d8100a488b40200083822e80a048001e107
  | 7, 5, 15 => 0x40280a010020c82e08050240baa00801c100a048049c11083822f80a0481402337050b40a010d00082e080502468050d801c100a04815f00100393c100a0481400197278240a12008005ce29050240a3c00801c100a0480401eb083822e00a04a94020070402812051e002f2e2f05024ea1200801c1453028480200083828d02d0284802007
  | 7, 6, 0 => 0x2782014090e01466e00050240a01088398140902848020072b8201409028062e1170402812050080070e000502472051e00185e0805024680500393c14090280400417b78a414090280400f7c0514c0a1200801c10090e01402331738205a0602804000f7050240a01000401ce08048165801000b9c100a16814020028b80014530284802116
  | 7, 6, 1 => 0x5402014910280400e08050b4020007841c0008050240a0006b00014095c9000a006040280a010020d00e0a048142401000a9c100a04b880200083824384802804004170502468390280400e08050240a01db001c008a050b40a010035f0140902804000e704028120500803d8e080502472050003dc142d0e0e40a01003822f40a04814220f7
  | 7, 6, 2 => 0xb782812051e00082f7c05024240100041c100a04814000f0cb8240a12008001e2e714de814090280400e08ba029160500801c100a048d00a0108b800140909004221060402438051e0005cf31050240a0100105c100a04ae4ea05003de814092001402007002c414090280400c08050240a0100659c140902804002772b82014090286c02007
  | 7, 6, 3 => 0x1482014090280400e08048140200170adfe008050240a01003820140902880002a70514c0a120086800f695882812051e001c9e0a04814240007bd94100900800202e7e482014090280400e0a048c4720500801c1170050b40a0100393ef40a048149c0070402813ef0280400e080502438750d001c100a0481403ee00382014090280401ed7
  | 7, 6, 4 => 0x14c06050900400c08050240a01f9001c100a37014020041bde81409028f0004170002812340280082c8605024ea0500801c100a16a240a0100380010060280400106050240a010d0001ce0a04870020008105c100a048700a3307b800123402848002e604028126b1e00020e0a04848020008149c100a0496c00102d3828120500fc400417
  | 7, 6, 5 => 0x4028120500af33ee08050240a3c2d801c11d805014020041b82812050003d2e4170402828050080106e0a370b40a0100105c140909004340008382014090e0e434007040285a0500a3400e00050240a010033db2a29050240a01003820140971004340070445014091e00020f6d04028120100041c00080502462200030201205090f0002e7
  | 7, 6, 6 => 0x4028121c0d00032e08050240a0108a5dc100a1681594010038201409028001e2b70402813f30280400e0a04a6c0a0100105c100902804002a17382014098a814002a7ec0285a050080082f6504028120007841c14090916c0200083800100a4a014020060502424010004082e08050240b4400801c160a048700a0100393c520a0480400107
  | 7, 6, 7 => 0x398201409028f000e4f040240a00078b9c000803014021a0030bc140909004002b727828120527000a2e0a04804002708105ed20a04814780020bde814090280400747050b40a0100104d2ed8bd028120500801c000804804221017313c100a04814002a70034c14090280400dc8050240a0100105f1a0a04814240108b8001205008004e2e6
  | 7, 6, 8 => 0x7602812050900400e00040180a0100105a6208050240a0015380014a620014020061482812010003c20e08048040010290b9d140a049d40a010038281234028487800705024240100040b4e08051a0a60500801c100a0481402003a3828120500802fe41704450142d0280400ed804028120500801c100a04b2402000838285a050080082707
  | 7, 6, 9 => 0x52445a050080082f74050240a0007905c520a04804001007382012010d000202e70002812050003c4ec2f04028123c00041c140918814243c00382014533a814020071782014095280400e82bd028120500801c1009241d40a010038231a0a168140200704028121c1a01400e08052440a010020dc9f83050240a0100382014a63a81402007
  | 7, 6, 10 => 0x4029e40500802f2f7a05024680509001c5e0805024360100382014090280401407fa82014090280400e2904028123c00041ef48a050240a0108b828dc221681402007045f014090003c20e08cd828120500845c5e0a04814240108bdd014091c81402007b2820148b0280400e000402812110784189e0805014020041b820140900fd000107
  | 7, 6, 11 => 0x50240a0100038e0e2f04028120500d25c0029050240200083020140902805c80070402812af1e00400e08d682812051e001c100a048001e1029380014092000400106050240a3c008004ee00040299605008018100a168154a01003820142d0280400a2704028120500cf800e4f050b40a0100105c10092d80400101738201201000405c417
  | 7, 6, 12 => 0x20dc060280400c000502438120d0018100900800205a1738201405008001e8370402a442d0280400e08052440a1600801c14090e0e40a1a003dbc14090280401a87b782014090084420fd404028120500801c11af050240a3c00382812050080082ff7040285a050d80400e08050240a0007e15c12752001402001738009e0a0493800106
  | 7, 6, 13 => 0x2028060280400c29040285a0500801c102d028049c0017393c100a04814023370402916050080020eec040240a01000b9c100a048700a004bb80014091e00020416050b40a010003c82e4f04028120008169c100a048700a1a08b800520a04804005260402490050080032e0a04815c40100105c100a048147800d8380014090293800516
  | 7, 6, 14 => 0x402812390080020e08bd028120108841c00080522c0a0108b02014092d8001e10727828a6050900400e0805024000f08105ef40a04814020013bef0520a0480400107
  | 8, 0, 0 => 0x2014090093800107000201409b701402007b2822f80a04814020080064c100a0481402007005bc100a04814000f7b282014090280400108000201409028f0000f7004c4100a048147800700000142d0280400416000201409028001f3f700000100a02804008360013c100a04814780070002014090280401a87045d01409028040041800020140902804002770002012051e004002e7
  | 8, 0, 1 => 0x281275028040041700022f80a0481402117045f014090280400108000bc100a04848020070002014090280422107b282014090280434008045e81409028f0020080002014091a01402007000001409090040010600020142d0e0140200700022f40a04814000f700000140902804000e60402812752001402008b78201409028f0020081782014093a814020080000014530284802006
  | 8, 0, 2 => 0x402812052d8040010804028120500800204180002014090280578007000201409028040097700020140902804341170402812050086800108b3dbc100a048140200827822e80a0481402008045a41409028f00200800020140902804019f700028120509006ae007000000008030140200500020142d0284802007000201409028f21400704028120500800205280002014091881402007
  | 8, 0, 3 => 0x23360a04814020070402812050086800418000bc1409028480200700000100a048001e10604028121c3a8140200804028120500800205a8178201409028049c008045d0140902804000f817820140902804002b800023460a0481402007045e8140902806d0008045f014090280400418b3822f40a0481402008000201409028042241700000100900800202e60063414090284802007
  | 8, 0, 4 => 0xbc100902804002e798d94100a048140200800022f40a048040010700000100a45814020060002014090e0143400727d94100a048140200804028121c0280400198005bc100a0480400107045c2f40a0481402008e4022e80a0481402008000281205009380041700021140a04814020070002014091e0040010704028121c1c814020080402812750284802008005e9140a0481402007
  | 8, 0, 5 => 0x178201409028f002008040281205008001e10800028121c0284802007000001205008005c416760bc100a0481402008000bc100a04814000f70402812050080082708045d0140902b880200827822f80a04814020080013c100a04814021172782014090280400108c982014093a8140200800020142d02804da007005beca0a0481402007045f3060a0481402008b2820140902804000f8
  | 8, 0, 6 => 0x5bc14090280400417040281205008001e41800020121c02804002e70002812051e004004170402812750280708008000281205090040027704028127502804019f817822f40a04814020080000014091c81402006000001409028001e416278201409028040041800020140902804017970402812313a81402008b78bc100a048140200800020140902804220f7e4594100a0481402008
  | 8, 0, 7 => 0x28136e02848020070002812054e004004177602014090e014020080002014090296c020070002014090e014000f7000201409028f09c00700022280a048040010700020120509004002e7005e814090280400417005e01409028040041704028120500800820e80468c14093a81402008045f0140902804017f8b38bc100a04814020080013c100a048700a0070002014090280400527
  | 8, 0, 8 => 0x9893c100a048140200800020142d0280400107045d0140902806d4008000a4100a0480400107000bc100a0480400107045e814090e01402008040281205090f00200800020140902f400200700028120500e0400417000201409028f0002a7000281234028480200700020140902848000f7001cc100a0481402007b782014090e01402008000001409028487800604028121c028f002008
  | 8, 0, 9 => 0xa414090280400107005bc100a0481478007004c4100a0481402007005d014090284802007045c014090e0140200800020121c240140200700020142d028040041700020142d0280434007045d01409028049c00800023060a04814020070000014090080020416b6822f80a048140200800022f80a1681402007000001009028f0002e6045e8140902848020080002014090288002007
  | 8, 0, 10 => 0x402812750280434008000bc140902804004170002014094d8140200700023b00a1681402007000201409090040010700020142d0a01402007000201409028001e97700020146e168140200700020140902804000e700022f40a048147800700000100a048d00a006045f014093a81402008040281231028f00200800020145302848020070002014090e004001070402812750280400108
  | 8, 0, 11 => 0x20140902b8802007000201409028049c1171782014090e014020080402812050093800108b693c100a04814020080013c100a16814020070468ef40a0481402008000201491168140200700022e80a04814000f7005941409028480200700020140902c280200700020140902804017f704028127502804004180002014095b0140200700022d20a048147800700720100a0481402007
  | 8, 0, 12 => 0x20120500800202e700594100a04814000f700028120509004004172782014093a814020080002812050900434007045a6e80a0481402008005b4100a048140200700028121c028040041700594100902804002e7045e9140a0481402008005f0140902848020071782014090284802008000001409028480211600000100a048f00010600020142d02804000f70002812050900400107
  | 8, 0, 13 => 0x4028121c02848020080402812051e00400108000201205008005c41700022f80a04814000f7b2822f40a048140200800000100a04814220f600020120500868002e7000bc100a0481478007000201409028001e107178201409028062e00804028127502804000f8b7d94100a048140200800020140902b2402007c98bc100a048140200800000100902804222e600020140900af000107
  | 8, 0, 14 => 0x20140902804001970402812051e00400418b7820140902804340080002014091c8140200700022f40a0481402117000201409028001e417045e814090280400108000001409028f000416005bc100a0481402117045e814090280401798000009e0a048149c006045f01409028f002008b78201409028040010800000520a048140200600022e80a04804001070000014092001402006
  | 8, 0, 15 => 0x402812310e014020080013c100902804002e70000014091a0142400600020140902804002b717822e80a048140200800594100a048040010700028120509004000f70002014090e01478007045d2ba0a0481402008045e814090280400418045a6f80a0481402008045e8140902804340080002014090e0140233700020140902cb00200700022d80a04814020070013c14090284802007
  | 8, 1, 0 => 0x445014090280400108278201409028f002008000201409028040185700020140900800205277613c100a04814020080013c100a04814000f700022f80a0480400107000201205008001e2e700000100a0480422106005d014090280400417000001409028040027600020140902804002a704028123402848020080402812051e08002008045c2f80a04814020080002014090284878007
  | 8, 1, 1 => 0x45d01409028480200800020142d028049c007003b0100a0481402007045f0140902a940200800020140902804013f700020140900800205a7b7820140902804000f80002812752001402007045d014090e0140200827822f40a048140200817d94100a04814020080002014092d804001070002014090080020417988201409028f0020080002014090086800107b793c100a0481402008
  | 8, 1, 2 => 0x178201409028043400800000100a04870340060402812051e4280200800022f00a0481402007e45bc100a0481402008278201409028040051800000142d028480200617822f80a04814020081482014090280400108000bc100a04814021170059414090280400417045d0140902804019e800020140918814780071782014090280400108000005e0a0484802006045e8140902804000f8
  | 8, 1, 3 => 0x28127502848020070002014090280400517000281205008680041700020140902807020070013c100a048040010700000102d02804002e6040281275028049c00800022d20a04814020070059c100a0481402007b282014090e01402008002a0100a1681402007005f014090280400417178201409028040041800020140902a700200700000140902804224160002812050080020417
  | 8, 1, 4 => 0x20127502804002e700020142d0280400837045f0140902848020080002014090284802117b6dbc100a0481402008005bc100a1681402007040281205090040010800022e00a048140200700000100a2981402006045f014090e0140200800000100a16814000f60002014090e01402117000201409008001e10704028121c028040010800001140a048140200600028121c1c81402007
  | 8, 1, 5 => 0x13c1409028040041717820140902804000f8000231a0a04814020070002014093a814000f7000281205090049c00700020142d028580200700022280a0481402007000281205008008270704028120509004340081793c100a04814020082782014090286c0200800020140902b28020070468ee80a048140200800022f40a168140200704028121c0280400418c9d94100a0481402008
  | 8, 1, 6 => 0x100a168040010600028120500800820e7000201409028f0340070013c100a048149c00700000102d0301402006000a4100a048140200700020120500938002e70002014092001402007000281205008001e417045e814093a814020080002014090286c0200700022f80a048147800700022ba0a0481402007000201409028f000107b782014093a8140200800020140902a9402007
  | 8, 1, 7 => 0x201409028f04000700000520a0480400106005bc140902848020070402812051e004002a804028120509004000f8045d014090280400108045e81409028049c008000281205090f00200700000140902848000f627820140902848020080002812b6028040041704028120500af0001082782014090e0140200800000120509004002e6000201409028f00041700000100a048143c006
  | 8, 1, 8 => 0x45d01409028043400800020140902804019e7000001009028001e2e6000bc100a1681402007005e81409028480200700000100a04814002a60002014093a804001070002014091a01424007
  | 9, 0, 0 => 0x201409028001ec00040240a01000b98000a0481424010030201409028049c0070402812750280400e00040285a05008018100a04814020007b93c100a04814020070402812050080082e08050240a010d001c117c050240a01003800100a04814021160402812050080020f6504028120500801c1174050240a01003800100a0481478006
  | 9, 0, 1 => 0x402812050900400e0805024380500801c000a04814020020b0bc100a04814020070002014090080020c08bd028120500801ede08050240a010038201409028f002007
  | 10, 0, 0 => 0x100a0481402006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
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
  | 0, 0 => 0x98b96b1c0f01e0fcd8807e1e01000cc8d398783f07c2af2eb47e3dc7b3fd8201fc20040033234e7f1fe3fcfabcbad64730e630c9b2d1416a2d4e
  | 0, 1 => 0x5434529b8cf19cc0000000e01c0301030421b8c718cfcdc90fe1f01603ffffff9c0f81f0fffc807fff01000f10fc1f823ff803fffffe100e01c0
  | 0, 2 => 0xffe201fff8040030034c6000fc140fff201fc7804003cdbfd6000e0140cc8d398403f07033234e6100e01c0cd934bafa574ac4cdcb19e1f03e0f
  | 0, 3 => 0xffe201fc7804001d9f3db6f7bef7ffd8201fc2004003bf3ef79fcff9fccc8d398403807022224a4100c0180103042180c0180fffbff6100e01c0
  | 0, 4 => 0x3372c67bfc7f8ffffc90ffff01603327cf6585e8bd3ff60807f0801000ffffffe4738e733efbff6100e01c0f98201fc20040022234e4100e01c0
  | 0, 5 => 0xffffff8783f07c00037f8000feffff36ff5f87bffd3bcdc807e1f01000000000787c0f83d10410a2e11c231fffffffc7f8ff3ccdcb19eff03e3f
  | 0, 6 => 0xcc9d3b8787f07c7fffffff1ee3fcec88d398403f0703bf3ef791ce39cc224cb440528a533ff8807f0801000ffefbdf7fbff7fb8d080781c01000
  | 0, 7 => 0x3372c60380700c0ff8b31ffe03ebedcbd7b9f8ff1fceefbef5d1ee3dce3772c67bfc0f8ff2234e6100fc1c0efcfbd8403807000000018fc1f83c
  | 0, 8 => 0xf98ff98403807022275ec301e03c1bbefbd0f87f0fc7af3ef791cff9ccffffff840780707ef8807f1e010000000007bfc7f8fffbb6f6100e01c0
  | 0, 9 => 0xffffffe4738e732af2eb4100c0180ffffff8403f0703ddc807e1e01000f36ff58003f050262e5ac7e3dc7b3776284f3f87f0fbbf08079fc01000
  | 0, 10 => 0xf36241f8780580bf60807f0801000c88d39840380700cd8b11e1e03e0efd8ff9fc23fff00cdcb18000000000000001b8c718cfe6ffaff0bfff83
  | 0, 11 => 0x7bf87f8f8ffcb39fff03ebf3362c478780f83b3274ee1e1fc1f1bbfbef7c7f0fe3c8d0a1181c0380c3372c678780f83b0074ce001fc141
  | 0, 12 => 0xf10fd3f823ff9cfcdbfd60e1e017100000078787f83b3234e6100fc1c0f13fc3f82fff80f3234e61e1fc1f1ffffff8787807c69d6e9d8fdc393d
  | 0, 13 => 0x337284787c0f03befbff7f1efffcea34ba560730e43009c0180f70003fbbffff7c7f8ff3ff63fe7f08fffc000000078787f83bffbff7f1efffce
  | 0, 14 => 0x73f87f0f809c0180f70003ffeedbdd7dbfb7f8000001eff1d030ffffff840380703ff8807dfe010003372007bfc740c000000181c0380c
  | 0, 15 => 0xcc8d39e7f3fe7f3e63fe7f08fffc0fffeb5878280503ff3ff7f1cfffccfff201fffc0580f360c269e85d0b0fd8ff9fc23fff038d3ed781cff94c
  | 1, 0 => 0xfff20bfffc042c7fffffeb09e13c1f36ff5f87bf45033274ee100e01c00c900a0784002c7fffef6100e01c0afdbaf67f70e6f422002010000080
  | 1, 1 => 0xfbeffd8403807033234e61e0e01c0abcbad64730e6333275ee100e01c0f98fe9fc23ffe03fffce6100e01c0efcfbde7f3fe7f0cdcf39e1f5febf
  | 1, 2 => 0x4404108380f01c3d43f47e08ffe40fff209fffc04203d4ff4fe08ffe40f37ff7f87fffd3fffc90ffff01201ffeffdfffbffffbefbff7f1efffce
  | 1, 3 => 0xcc9d7b8783f07c33274ee1e1e01f1f36ff5f87b8e532af2eb5fffdffbfefcfbd8783f07c3ffc8079fc010007772c6fbfc7f8ffe63fa7f08fff80
  | 1, 4 => 0xfbe201fc7804003ffbff7f08fffc0cc8929878300603ffbef7d1ee3dcefff209fffc042c000400800100001f36b21f87b044000036f0000fe9fc
  | 1, 5 => 0xcc8d398783807033234e6100e01c0fffffffc7f8e7303200201e0000b0fbeffde4738e7333237fe100e2fcf1030421b8c718cffffffff1efffce
  | 1, 6 => 0xffff39fc7f847033234e7ffffffff3372c6787c04003bf3ef791ce39cc02700603dc000fccd8a11c1e03c0effffbd840380703ffc807fff01000
  | 1, 7 => 0xf77ff7f87bffd3bffffffd1ee3dceffeffd8783f07c0cdfbd9e1fa3f4ff10fc1f82fff80fffbef6100e01c0ffefbde4738e733ffc807fff01031
  | 1, 8 => 0xf10fc1f823ff8c6af2eb591cc398c3aecbc545a8b73bef3fb7f1cfff8c0c90080784002c3c47f0fe09ffe01dcbd7b8783f07c14091426023c642
  | 1, 9 => 0x112427bfc7f8fccdcb19eff1fe3ff36ff5e0738e533fffffe100e07c3f10fcbf823ffac73234e61e0e01c0cc8d39840380703c43f5fe08ffe7f
  | 1, 10 => 0xfffffffc7f8ff3eaf2eb591cc398cfffffffc23fff03e63fa6100e0180ffffbd840380703bf3ef79fce39ccf36f31f87bf4503bf3ef791ce39cc
  | 1, 11 => 0x23428463f07e0f3c43f47e08ffe700410020384000c7fffffe301e03c1fff203fffc04007fffffe1e1e01f106701603dc001fffffffe100e2fcf
  | 1, 12 => 0xf10ffdf823ffff3c43f0fe08ffe0123428460700e030c9b2d14f6bed7ef36ff7f87bffd3f3230c61e0a01404400008380700c0000001eff03c0e
  | 1, 13 => 0xf10fc3f823ff8c4c9b2d1416a294c0c900a040000203ffffff9fcff9fcffeffdfc73fff300041082e11c231ffffffe4738e733c43f07e08ffe33
  | 1, 14 => 0x326cb4585e8bd3fc43f0fe08ffe030ac02c07dc006fcc9b2d16f7bef7f3372c6787c7f8ffc43f1fe08ffe0fffffff9f8ff1fcff63fe7f08fffc0
  | 1, 15 => 0x53d87b0fb3234c61e0fc1400c945a0784f1bcfcd8b17e1e03e0e367cb653de8b5fc19c0180f70003f0410020384000c73234e6100e01c0
  | 2, 0 => 0xdbc0003fb7fb3235ee1e0fc3f1ffeffdfc7bfff3bcdffdfe1ffff4f0010421b8c718ccc9b2d1416a2d4e000dfc0003fbffbc43f07e08ffe3f
  | 2, 1 => 0xffffff8403f0fc7fffffe1e0e01c00000001b8c718cfc43f07e08ffe0fffeffdfffbffffaefbef4100e01c00000000b84708c40000000e100031
  | 2, 2 => 0xabcbad0403006000037d0000fef4ecc9d7b8f87f0fc7ffcb1ffff03e0f337284787c0f03bcdc807e1f010001030427bfc7f8fcfbb2f15f6a2dfe
  | 2, 3 => 0x10020384000c7fffffff1fe3dcef51fc3f823ff803ffc82ffff010803372c6787c0f03b364d2e9e85d0b0fff201fc20040033234e61e0fc1c0
  | 2, 4 => 0xdfe0003fbf3bc43f27e08ffeb0f53fd3f82bff90b3234e61e0e01c0367cb653de8b5ffefbff7f1efffcef10fc1f823ff8c0c9b3d9416a2f4f
  | 2, 5 => 0x7bfc7e0f0c9f2d9417a2d4ff36ff5f87b84502ebb6f5516e2dce326cf6505afbdff3234e61e0e01c0cc8d7b8783f0fc4000319eff1fe3f
  | 2, 6 => 0xabcbad67f37e6f0000000000000003372c650580b03bfbf7fe7e3fc7f31cb04a1f8c01acf3275ee3e1fc3f1fffffff47b8f73840c109e1f03e0f
  | 2, 7 => 0x543452800080101d9b2d34f6bed7efff201f7f8040000037f0000fefcecc8d398783f0fc7cdbfdfe1efff7f0000007bfc7f0fbcdae97e1ec390c
  | 2, 8 => 0xf36ff5e073fe5323264ac1e1c01b1327cf65bdefbdfeefefbdf1fc3f8f337284787c0e033fffffe100e03c1fff203fffc040c4cdcb1981c0380c
  | 2, 9 => 0x767cf6d05a8b5383243381e102ebfffffff8f87f0fc510410a000000000c80080780002c03240201e100080326cb440528a533fffffff1efffce
  | 2, 10 => 0x888929040300600fbf2f9516a2dce3372c6787c7f8fc00410820100201fff243fffc040033234e61e0fc1c0cd9309afa5742c3c43f07e08ffe00
  | 2, 11 => 0xdfe0003fa7f372f5ee703e07c3fffeb5840280503cdbed7e1eff94cfd8ff9840380700c982114f61ec3efeedbdd45b8b73bffffffffeffffe
  | 2, 12 => 0xfffffffffff47c3fffef61e0fc1f0ffffffd45b8b73bffefbffffc3f8fcd9f7bac2784f07e63a87f08a3d002342847bfc7f8fffbf7ff7f7fefff
  | 2, 13 => 0xffffffffff84703fbb6f7516e2dceffffffffff8e733ffeeb7fffc11800000007bfc0f03aaf2a9591c8390cffffbdffff8f73aaf2ca591cc1180
  | 2, 14 => 0x5434529b8c80103ffc807fff1d6330004100000f01c3fffad7fffa3d4efffffdfffffff3aefbef4100e01c0fff285fffc0e033fffef7fffff9fc
  | 2, 15 => 0x4520000f19ceefbce5d1ee11c0fff2c7840000003ffeeb7fffc398cffefbd8783f07c3fffce7ffffd1f00000c600000b83fffc807fff1fe3f
  | 3, 0 => 0xabcbad647304603bf3ad79fca394c00000000007b8feab26b5114c298cfffbad84030060150d0426e33c070326cb47bfeffdfffffef7fffe11c0
  | 3, 1 => 0xcc80018780700c00000000001c030ffff39ffff847000001080001c231fff201fffc0f83ffffce791ce11c05434528380f01c3ffd847fff3d070
  | 3, 2 => 0xfff243fffc048055090424e23c472fffffffc7f8ff3ffffcc7ffffd140ffffffd7dbfb7f8000001eff0380cffffff8783f07c00004200005c0b0
  | 3, 3 => 0x112422824048040005280005c2b1ffffbdffff8f73bffffff516e2dcefffb29ffff04603ffffffffffffceffffff840380700000000a0901201
  | 3, 4 => 0x718cffffbdffffa3f4fabcbad44530a633fffef7fffe3dceffffbdffffff7fbfffef791ce39cc000c300382f05c150d0426e320442
  | 3, 5 => 0xffff39ffff84703ffffa7ffffff80ffffbdffffff7f80000000001c231fff653fffc84102efefbd91cc398cfff201fffc740c0000000ae91d231
  | 3, 6 => 0x4d60000fb9fe2224a41e0dc1b0abcbad7c7f0fe3fffc90ffff1d231cc8d39878380703fffef7fffe39ccfeedbdd45b8b738000001c1e03c0e
  | 3, 7 => 0xbbfbef04030060114490aae91d231fff2c7fffc04003fffffffffe3fcf44041080008010150d14a402204420000000380700c000000060300603
  | 3, 8 => 0xffffff878380702af2fbd91cdfbbdefcfbde7f38e733ffbef75f6fedfeffff39ffff84702af080591c0380cabcbef64730fe3fffeeb61e0c0180
  | 3, 9 => 0xa0000002c6af0a1591c0380cffffbdffff8f738000001eff1fe3f337ef60002805022224a591cc398cfffffff7fbff7fbfffffffffe3dce
  | 3, 10 => 0xffff39ffff84700cdbad1c1ea3d4e0000000380700c3fffffffffe3dceffffffffffff7f889229181c8390cbbefbd747b84702efbef5516e2dce
  | 3, 11 => 0xffffbd8783f07c0cddb59e1f3fe7fabdbef6c770ee37fbb6f75f6e2dce00000000000b83fffee97fffc390cffffbde4738e733ffffd7ffffff4e
  | 3, 12 => 0xcc8d7b8783f1fcffffffe100fc7f3fffeb5e4728e532af2e9591cc390cfffff5ffff845033234e67e3fc7f3fff201fffc0e033fbb6f75f6e2dce
  | 3, 13 => 0xfeedbdc4538a730c9b3d9416a2f4f00004200000180c00010800000201234aa460720e433fffef7ffffd1f0fffffdffffffffbfffffffffe11c0
  | 3, 14 => 0xffffff8403f0fc4cdfbd9416a2d4efee9add7db0a630c9b2d1e1fa3f4f326cb4707a8f53bfffffffffff9fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaa08216543286a3f8b0c7eb210000fe2c31ffcbf97eaaf6fba6a234452fe2c31fa0040003f8b0c000d01a05abdbef65772eeb7f8b0c1432a655a
  | 0, 1 => 0x5424109a88d1148000007ff2fe5fa0000009a88d114bf8b0c7eb210000fffffe000000003fff0c7fff10000f00fc1fa03ff803fffff800000000
  | 0, 2 => 0xfe2c31ffc840003f8b0c7eb2fe55afffc31fac840003f8bfc000000000fe2c31facbf956bf8b0c00000000001d3cfaf3566a94074f3800d01a05
  | 0, 3 => 0xfe2c31fac840003f8b0c36b2b655afe2c31ff4040003fffffffffffffffe2c316543286a2a82085950ca1a8000000000000003f8bfc000000000
  | 0, 4 => 0x1d3cfffffffffffff0c7fff10000fe2c3050ca9956bf8b0c7eb210000fffffe003406817fffff800000000fe2c31ffc840003f8b0c5d72ee5fa
  | 0, 5 => 0xffffffffcbf97e8000f38000efffffe2ff1facbffd6bf8b0c7eb21000000000000340681400000228010000fffffe003406814074f3814d01aa5
  | 0, 6 => 0xfffc3ffffff97fffffff800001a00fe2c31facbf956bfffffd95dcbbadfe2c3050ca9956bf8b0c7e8010000ffffffffffffffff8b0c7eb210000
  | 0, 7 => 0x1d3cfffcbf97e8000f0014001aa0fe2c309a88d114bfffffdd7feffff01d3ce003406817f8b0c7ff2fe5fafffffe000000000000007ffffffff
  | 0, 8 => 0xfe2ff0000000003f8b0c5d72ee5fafffffe8a0040003fffffffffffffffffffe003400017f8b0c7ff210000000001ffffffffff8b0c000000000
  | 0, 9 => 0xffffff65772eeb6af6fb800000000fffffffacbf956bf8b0c7eb210000fe2ff1facbf956aa820826a23445201d3ce8a3446817fff0c7fff10000
  | 0, 10 => 0xfe2c31fac840003f8b0c7ff210000fe2c30000000000074f3800d01a05fe2ff1fa03ff800074f38000000000000009a88d114be83f87fd0fffa8
  | 0, 11 => 0x1ffcbfffe8074f3814d01aa50003c0000006803f8b0c7ff2fe5faabdbef65772eeb4074f3800d01a0501d3ce000006803fff0ffebffe55f
  | 0, 12 => 0xf00fc1fa03ff94bf8bfc014d000a5000001ffffffffff8b0c7ff2fe5faf00fc1fa03ff803f8b0c7ffffe5fffffffe000000002a82f85810cbb08
  | 0, 13 => 0x1d3ce003406817ffffffffffffffaa0be160432ec2007403802f00057ffffff75ffbfffff8bfc7eb2fff5a000001facbffd6bf8bfc7eb2fff5a
  | 0, 14 => 0x1ffffffffc07403817f001fffe2c31ffcbf97e8000007ffffe5faffffff6543286a3fff0c7fff1000001d001fffff97e800000595dcbbad
  | 0, 15 => 0xfe2c31ffffffffff8bfc7ff2ffffafffc31ffcad956bfffffffddfffadfffc31fffc40000074f3ebcd59aa5fe2ff1ff43ffea3f8bfc7eb2fff5a
  | 1, 0 => 0xfffc3ffffc40297fffff800d01a05fe2ff1facbf956bfff0f80000000001d00e053400297fffff800000000abdbef65772eeb407403814d000a5
  | 1, 1 => 0xfe2ff0000000003f8b0c7ff2b655aaa0be165432eea3f8b0c000000000fa0fe1ff43ffea3fff0c000000000fe2ff1ffcbfffe8074f3800d49aa5
  | 1, 2 => 0x5424109a88d114bd0bf47e80ffe00fffc3ffffc40297d0bf47e80ffe00fffffffaffffd7ffff0c7fff10000fe2ff1ffcbfffebf8bfc7ff2ffffa
  | 1, 3 => 0xfe2c31ffcbf97ebfff0f814d000a5fe2ff1facb6ec22af6fbfffffffffffffffffcbf97ebfff0c7fff1000001d3ce8a3446817e83f87e80ffe00
  | 1, 4 => 0xfffc31fffc40003f8bfc7e80ffe00fe2c31ffcb686a3fffffdd7fefffffffc31fffc4028007403800d00005fe2c31facb68420000f38000effff
  | 1, 5 => 0xfe2c31ffcbf97ebf8b0c000000000fffffe003406814000000140000a0ffffff65772eeb7f8bff800001a050000008a0040003ffffffeb2fff5a
  | 1, 6 => 0xfffc30003400003f8b0c7ffffffff01d3ce003400003fffffdd7feffff01d00e053400294074f3800d01a05fffffe000000003fff0c7fffda1a8
  | 1, 7 => 0xfe2ff1facbffd6bfffff800d01a05fe2ff1ffcbf97ebfffff943fa7f5ff00fc1fa03ff803fffff800000000ffffff65772eeb7fff0c7fff100a5
  | 1, 8 => 0xf00fc1fa03ffa96af6fbd810cbb08fffc3e55fe997ffe83f87fd0fffa801d000053400283c03f07e80ffe00fe2c31ffcbf97e95090426a234452
  | 1, 9 => 0x1d3cfffffffffc074f3a6af35e57fe2ff160432ec23fffff800000000f00fcffa03ffa97f8b0c7ff210000fe2c3050ca9956bc03f3fe80ffe57
  | 1, 10 => 0xffffff65772eeb6af6fb800d01a05ffffffff43ffea3e83f8000000000fffc30000000003fffffffffffffffe2c31facbf956bfffff800d01a05
  | 1, 11 => 0x1d3cffffffffffc03f07e80ffe52000000000000003fffff800000000fffc3ffffc40017fffff814d000a505f01e00bc0015ffffff800001a05
  | 1, 12 => 0xf00fcffa03fffffc03f3fe80ffe0501d3cf65772eeb7f8b0c7ff2fe5fafe2ffffacbffd7ff8b0c7ff2b655a0000008a0040000000007ffffffff
  | 1, 13 => 0xf00fc1fa03ff803f8b0c1432a655a01d00e000000003fffffffffffffffe2ff1ff43ffea000000228010000ffffff60432ec23c03f07e80ffe52
  | 1, 14 => 0xfe2c3050ca9956bc03f07e80ffe000bd02e05fc007fff8b0c36b2b655a01d3ce003406817c03f3fe80ffe05fffffe9a88d114bf8bfc7ff2ffffa
  | 1, 15 => 0x1ffcbf97ebf8b0c7ff2fe55a01d00e0534913dff8bfc7eb211a00fe2c3050ca9956807403800d0000501d00e003400017f8b0c5d72ee5fa
  | 2, 0 => 0x3ce0003bfffff8b0c7ff2fe5fafe2ff1ffcbfffebf8bfc7eb2fff5a0000009a88d114bf8b0c5d72ee5fa0003c00003bffebc03f07e80fffff
  | 2, 1 => 0xfffffe000000003ffffffff2b655a000001ffcbf97ebc03f07e80ffe05ffffffffffffffffffff8000000000000008a004000000000014d000a5
  | 2, 2 => 0xabdbef6543286a0000f00000eff5afe2c31ffcbf97ebfffffffff11a0501d000003400003fff0c7ebf10000000001ffffffffff8b0c1572a65fa
  | 2, 3 => 0x1d00e053400297fffff800d00000f00fc1fa03ff803fff0fffff1000001d3ce003400000074f3ebcd59aa5fffc31ff4040003f8b0c7ff2fe5fa
  | 2, 4 => 0x3ce0003bfd6bc03f07e80ffea0f42fd1fa8bff94bf8b0c7ff2b655afffc3e50fe9957fffffffeb2fff5af00fc1fa03fffebf8b0c1432a655a
  | 2, 5 => 0x1ffffffffffff0f943fa655ffe2ff1fac840003f8b0c5d72ee5fafe2c3050ca9956bf8b0c7ff2fe5fafe2fffffcbffffc000f3fffffffff
  | 2, 6 => 0xabdbefffffffffc000005950ca1a801d3ce000000003f8b0c26a23445201d00e053400297f8b0c228010000ffffff75ffbfffc00000000d01a05
  | 2, 7 => 0x542410000000003f8b0c36b2b655afffc31fffc40000000f38000efffffe2c31ffcbffffff8bfc7eb2fff5a000001fffff97ebf8bfc7eb2dbb08
  | 2, 8 => 0xfe2ff1facbffd6aaf60bd95dca1adfe2c30dacad956aaf6fb800d01a0501d3ce003406817fffff800001a05fffc31fffc40000074f3800d01a05
  | 2, 9 => 0xfe2c3050ca99568074f3814d01aa5fffffe8a00400000000000000000001d00e05340029407403814d000a5fe2c3050ca9956bffffffffffffff
  | 2, 10 => 0xaa0820000000003fff0f9432a655a01d3ce003526a9400000000000000fffc31fffc40003f8b0c7ff2fe55a01d3cfaf3566a97c03f07fd0fffa8
  | 2, 11 => 0x3ce0003bfffff8b0c000000000fffc30000000003f8bfc7eb2fff5afe2ff0000000000000007ff2fe5fafe2c30000000003ffffffff2ffffa
  | 2, 12 => 0xfffffffffff97ebffffffff2fe5fafffffe50ca9956bfffffffffdbbadfffffe003406817e83087fd0b650801d3cfffffffffff8b0c36b2b655a
  | 2, 13 => 0xfffffffffc40003f8b0c1432a655affffffffff6eeb7fffffffff10000000001fffed956aaf608595d82108ffffffffffffffeaf608595dca1a8
  | 2, 14 => 0x5424109a8840003fff0c7fff3445200000000009114bfff0c7fffb655affffffffffffffffffffdd72ee5fafffffffffc46817ffffffffffffff
  | 2, 15 => 0x9114bfff0c5d7fee5fafffffe000000003fffffffffdbbadffffffffcbf97ebfff0c7ffffe5fa0003ce000006817fff0c7ffffffff
  | 3, 0 => 0xabdbef657400003fff0c7fffb655a0000000003bfffea82085950ca1a8fffffe0000000015090426a234452fe2c31ffffffffffffffffff10000
  | 3, 1 => 0xfe2c31ffcbf97e8000000000ee5fafffc31fffc4000000000000000000fffc31fffc46817fff0c595dca1a85424109a88d114bfff0c7fff34452
  | 3, 2 => 0xfffffffffc468155090426a234452fffffe50fe9fd7ffff0c7ffffe55affffffffcbf97e8000007fffdbbadfffffe9a88d1148000000000480a0
  | 3, 3 => 0x1d3ce003406814000f3800049aa5fffc31fffff97ebfffffdd72ee5fafffc31ffff686a3ffffffffffff5affffff75cbb97e800000000d01a05
  | 3, 4 => 0x9114bfffffffffb7f5fabdbee404208423fff0c7fffb655afffc31fffff97ebfffffd95dcbbadfe2c31ffcbf97e95090426a234452
  | 3, 5 => 0xfffc31fffff97ebffffc7ffffffa8ffffffffffffffc00000000049aa5fffc31fffc40002af6fbd95dcbbadfffc31fffff97e8000006bcd59aa5
  | 3, 6 => 0x3ce00009795ea82087ff2fe5faabdbef65772eeb7fff0c7fff10000fe2c31ffcb686a3fffffffffdbbadfe2c3175cbb97e8000005d7feffff
  | 3, 7 => 0xabdbee000000000074f3a28d11a05fffffffffc40003fffffffff11a0554241000000000150904042224452000001af016028000000000000000
  | 3, 8 => 0xffffffffcb686a2af6fbd95dcbbadffffffffff6eeb7ffffffff2fe5fafffc31fffed956aaf608595dcbbadabdbef65772eeb7ffffffff2da1a8
  | 3, 9 => 0xe000000296af6fbd95d01a05fffffffffed95680000026af35e57fffffe000000002a8208595dcbbadffffffffffffffffffffffffb655a
  | 3, 10 => 0xfffc31ffff686a3fffff943fa7f5f0000009a88d114bfffffffffffffffffffffffff97eaa8208595dcbbadffffff75fc00003fffff9432a655a
  | 3, 11 => 0xfffc31ffcbf97e8074f3800d25e57abdbef65772eeb7f8b0c7ff2b655a000000000006817ffffc7fffdbb08ffffff65772eeb7ffffc7ffffff5a
  | 3, 12 => 0xfe2c31ffcbf97ebfffff800024452fffc31657608422af6f8595dcbb08fffff1fffc40003f8b0c7ff2fe5fafffc31ffff6eeb7f8b0c7ff2fe5fa
  | 3, 13 => 0xfe2c316543286a3f8bff9432a7f5f000000000000000000f3800001a05abdbee40760ec37ffffffffffe5fafffff1fffffffebfffffffffda1a8
  | 3, 14 => 0xfffffe000126a97fffff9432a655afe2c31ffcb686a3f8b0c143fa7f5ffe2c3175ffbffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 58 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 58 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 502 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 502 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 502 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 502 then wireAt i else 0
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
  | 5 => 280
  | 6 => 2525
  | 7 => 3989
  | 8 => 805
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x3baa6b343b02a2983a6cc6ce384c56bc377d550c3644513b350b98713462654233b02d18322986c0321e42ff30a647b83091956d2e4f88f629e461b1297b66ed296353722941f37428310dfb26ed4adc26eb532e2681da09259b28c824e489942497884923e749662275bdc321d22c861fbca8fc1c6f3ec11c3a23a11be86c361b662add1af4a6881a936ca81a444bfe19d6936319b4f61e16e6de4f16bf7b8316aa64b215d62fa0157206b213fe7873138e14ed1271ac971173d48c114832011134eb5510bd165b0ffbf4240df846780d0d39b90b039ede0ad399c408aa77330860db6c08456fb50707553d04e17af10400276f02e354b502102d88011c4f5e
  | 5, 1 => 0x74eb891874919f1874834f9a71111a2b6f89b22b6eb321426ea5f0f16e8795176e85df906e69c0856e5e7cc46df8312e6b7043d26a253a03683651f767db894d67943d2d671569dd65644826638fb5e162c213ce625b0aab621928bd6218d02261876aef6148bc486146bfba604978745f9b76055f961e7b5f18cea25db443715d4c72a75c9080125bfce2c15b33c3675b1bf04c597d2ebd5945171157da8a6954a1a40053c460655350ce1652ea9e77521669655204fd0c503f48ec4f097ae94db40e514ce9b25a4b3d040a4b34a51d498e224b492cfe7445886d83455d809f43478f02416830da41383a104130954940c391dc4075339e3f6cd8633c1bcf3b
  | 5, 2 => 0xb38a2a8cb1c754a0b183b577b03f59d0ad530977acb691b3ab528769aae62ab6aac7cedcaa5b657ca9844fffa958aef1a83bdc37a7e62363a66573c8a65fb18da5dc1d9ba2fb9d29a26ad458a0925596a07a421ba06b82709f721bde9f0161159e9b44709e3402039e0879449def07809dc7a4b49a58a62499aa0d35998cac6c9929b0f696d397a596ad12f395f64b109524a15a93ebaa2993d173a79351124a918250ad8fb2a0648f694fcd8f09ddc08ea93ec68e81f6928dd7b7548cf6a5468ced1e498a7a619389d0f4e288636069858cc2f6841d82e1821a8d87808067767ee81eae7d4d69c37ce889587bad12287aa62bfa7a9dcd0d789626647881ea56
  | 5, 3 => 0xe631443fe60d4c37e5f94cc1e5c489c4e5799169e41cd4bee32c222ce092cc34df4e93d0df4d40a0deab0e1ddd96599edcc20605dcaf172fdca24cd5dc9aa339da7f41beda48b309d9c48d6cd9a1f2bad931ccedd8c1d6e1d85faaf1d836cc20d7a50427d75563dad69b2cd9d5ea46fad4fef9d3d3a62f77d313d16ad2007e2bd06ea701cfeebb6bcfd4aa60cef6596cccdf32a8cc0535f0cb912fddcae9788bc92d580ec907e09bc8ccf82ec8373744c7563795c63b7097c5c62822c5bdc935c557e6dfc52ac617c4cafcfac4a39a2ec266f418c192ab23be5c7cd3bd40df44bce8ac3fbcd3dbd7bc411b58baeb6f52ba3cf498b727f4b0b6f056eeb6c81c4f
  | 5, 4 => 0xff758987ff46f18efe95e1fffe8d8312f9fa2b82f881551df7d68ddbf7bf3db8f76ff353f6ffc05ef5b5285ef3682e75f3286775f30a0b9bf0fbd313effe7b34ed01b9afebe2e004eadb240ee99299d9e884875ce87f2fd2e7a5724de63583fe
  | 6, 0 => 0x5d7069a05c3c28905c17ffb05bd8be805b823ad055035ea051d648404e466b604e2af1e04ce6b9704b3a78804aa9937047b02f804432f920432a73e0421e81203ddfe9703dd4ee703d6d76103ccd21603c1d79e03a9ed5e038e6100036fb926035fcea9034c940d031fab5e03146ef002f4eecb02e7297c02cb356c02b71fd002b5d80402a534e2029b3eb60282bed4026fbc420220f75e021ab2fa021246c70209e32f01ef62aa01ef415b01ce6ae201b60b0f01a2b95e01236b360113ab2a00e091fe00d6de4800c078b000bf18a700b29abb0090f86400820ba2007e90da006a05c900598859004c39f20046fdbb0046c7b8003983bb00308633001b9635
  | 6, 1 => 0xd0e71380cf9cfce0cf9ba7d0cea3ee90cd041020cc763690c98a3590c9485630c7d2cd70c281c460c1fbd590c0bba520be24b780bc500b50b7562550b6a25690b65fa650af743020ae213d90ab1918c0aa1a23b0a7a72560a6569ea0a4419f00a2f6f820a2b7f450a1816b00a0b2aff09d9ee1709cf589909c3f57709bb812e09ba3b3509a36db30972cc72092fd9580929356a090e9acf090848a908d7f62e08ae741608a714d308975f69081ff398080a3e6d080643e307ecbe7207d03541077ff064075d40f7075b3a91074f7601073faa210713074106e545e606b6b959068c91e3067fb8c50678a510065d6f640615621d06138f640606f6d305d7cea8
  | 6, 2 => 0x1271e3f51240b330120e687411f6914211ea843511d86e0811c5323d11a73b5d1194e2b1116b3cc71164c3401145fdb81131f99c1119c49911173b671102da52110055f710fc807d10fafe6d10de114410d77d8c10d1afae10bab9d210ae0d4d107ac0641067de2d1027325b10241e6c1010b230100076e50ffb10dc0ffa4b320fe65e5f0fb71aff0f9530ef0f84f5180f8085ec0f6a17a90f113e810efd143c0eee80ce0eda8e100ebb02e40ea867880ea05b510e751b5c0e49ffdb0e33c7b90e0cbe500e009cf00df560040de8c7ae0dc885e60dc001ce0d9e9ed20d9ceb350d875dbb0d7a66490d6e80150d6ace1d0d4f88a50d397a6a0d275f760d20d711
  | 6, 3 => 0x19f58fc019c16db3197e5ef618f2d46418c8c27d18b84cb6189f3a64187ed098187a49cf18347cde1823fdfb180932a318054c5517e7234017d7dd8917c2160a17b9e051178b6ae2178028051768b09117425245172c004716ba1b821678d05416597d23164e746c164dce8916159fab160be5361603466915e6266715e4d57e15e0cb1c15df752215d62fa015c8c4d415c44f1c15b2028b158def441582f96d152ea5b61520870b14e7260e14c746c714c27d32149a0353146dd67814498cb91434cea614219495141779ff13b78316139787a61371ea3b13688dd71355570113226ab6131dccf11308a8381300e3e212dff29612d1616712bc542a128e1422
  | 6, 4 => 0x2036d48f2024b7602019a7cd2017b21c2003e6de1fe5a0601fd230b01fc57b231f8f9bdb1f8b1adc1f84f0fd1f846a3d1f7af15c1f76f96f1f640a991f5ea4701f0e1e4f1f0a104c1ec2bef21e96d1cc1e8c28661e7aebc41e69c9711e59d8be1e159f0b1de8e6291dc8f4e01daf160f1d918f1e1d885ac21d56dfec1d4a39ee1d42d9121d22afa81cf0fe341ce951e81cced3aa1cc9c8a81cc719141cbde38f1c7d73901bea85751b84586a1b7a5ef31b7a52a51b76026b1b68ad511b5ed5021b4387511b149e5b1b11ba1c1afba9e41ae554351ae4d3311aace10f1aaa2ddd1a8556e61a6da2f61a55eaa71a3755351a3222491a2c019b1a25df461a11bc05
  | 6, 5 => 0x273eec91272a22b0271ebf0626e91cf426d818d726d20e7c26ca9fac2650177d264162392613e89125e3b21e25e2fa8f25d8eef825c887c4259e3e5e259d9ae0259d79a6259ae11124f7fe9d24df4e5224dc4a8924d836c724c81d6124afba6d24abf43224923cf9247f24cd244cca3b244bec2624348417241c102423ab793e23a8da9423a171912374b28423271a17230440f922f7085c22f1b08522e6910322e4b0a922d4d29022c7b82f22b4741e22b225a622931115228932ab227c8dde2275fa1d220e16192202340a21f40ce021e917de21cc876621b3b54221a84b1b210d261120ee921d20bd7cfc208e68742050e3be2050803e20492a72203f65b2
  | 6, 6 => 0x2e0f8b682d882c942d83b4092d780fbf2d768f1a2d2b17be2d1172de2cfaa9642cf2b4aa2ce88eff2cc176d02cbdd7f02ca7cc942c853f932c1e6bb52c1ace6b2c05843b2bf0eb492bedc5d12bda24cc2ba9dc9c2b86667e2b7d1e4b2b6d215f2b5c24492b3163af2b30fb482b2b2be02b0e9cb82b0459802ac299d12aa8c7902aa5d5152a925a042a8bfc232a7cdb4a2a586e662a1e644e29c649e729b8787e29b814fe29b56a21297a49a029290bc2290e5665290aec4228e637a928e3c90928ae58f32882113c28652b632836bf0e282b0811280d477327de549e27cc9fd6278e90352788d4ea2778e3cc27604ea0275f9c69275b920527561b7f27430ccb
  | 6, 7 => 0x34bd11df34ba879234b4ec9a3488f81f347d8d753430cc5234139c023390e8573387c5c4337f6d79336981e93358b8c0332d0163332475f032fc7e7c32dc4f9d32d17cb132c3bae532a8a430325beb013257006a324dcc693246ec3c31fc326731e0e34631d3830831cae27131b490a9317f201c3118a24c30e49b1b30846ae1307f632d307cd31a305b37cf30593f6c304608963040afb73040102e3037f61c301e8cab300cb76f3008d22f2fe2e0532fe1ae102fbc4a302f8ef9c22f8eeb872f5f720d2f3d79ac2f256ab02f107a2e2f0fc6952f0b22a42eefd7962ed02c682eba3ca92e9f17e82e9d9b7f2e6961a82e6423da2e5574d52e5295f42e2ae985
  | 6, 8 => 0x3ac9e5e13ac1ea403a89ab833a7e649b3a7a7bfd3a691c6e3a606af23a29f59b39fb7c9339fb5db839f7395239f4214739efa32739ef361939c0a0c139bddf0e39ba7a3d39b36bea39a841c4398219fe397439aa397280993933b0923932ec553918c32638f2304838ea5dee38ace3003899b79b3860a14c385ebc633851655338430894383438e6381aa4aa37f2c06537ec5b7937dc4b7137d6f3e737b4eabe3792c9a937912b61377f88bd37178ada36e6415536d9576736b71eba36b5e23d36a875f736901532368a6e063687d57736369b91360b396b35a8fe4b3588982935525527355110d63546eb7a3543c16a353452f03526b3d834e1be4134bd92e3
  | 6, 9 => 0x40f6b53a40ea444840cc880140c829fe40b9f58840aaf09740a84f93409b99ae40861e54407cf673402e56614027ee413fd7f39d3fb12da63fa15a7b3f83c2aa3f7e30463f7a954a3f699ed53f683aa73f58e8e33f4273433f328d423f2786f23f07d8703efeb6543eef160e3ecda1333e91306c3e8abf5a3e88570e3e85270d3e5979943e3881ff3e31f0093e242ad43e1d34483e1922083d4cb9023d22d0e43d20cbc33cfd7ba73ce43d173cda17683c9ff6dd3c7799283c5a5e5c3c3ea6853c3cfd023c394efb3c331bbc3c089ce33c0591823be654c73bce38183bcc4b8e3b97b0ca3b8ad5223b6b9d593b5cf6653b5795e63b477c6d3b384fb03af55ff7
  | 6, 10 => 0x47d0ab9d47b3649447a701874795f7d54787446047504e6d473265e847224d9e4707790446e4515146d1d88146c577804695283746778b7d4668f82b465e754346564073461fc85745e87e6b45b8653245a6d6c3456990d644f7173444bc3b874497fb324489aefb44643ad1445d520b4459c9ea4450b1f244504dfe442eb0b3440c199643d9f95c43b89a5d43a4ce57438fcc9b438a851c438645da436ceb434305a5c342f6f31e42cfc30942c4c09f42c28cb242bff28a42ad9c65428b92a6426ebeb5425942fe4257b2d14250031e424b1022421e5f3741ff933541d36d7f4188d689417a81cf416c130a415b260b4145c1f6412e5a2d412e24b94110b643
  | 6, 11 => 0x4e08c2864e05c0334df7eb2c4dcd1ccc4dc300ae4db44aab4d9924194d982ba04d7eddfe4d7a17604d751c764d461be34d3dcf844d27dba44d23a4154cdb938c4cd391e84cc85e894cc6026d4cc3d6cf4cb19c2c4c856c514c7f9d1c4c6374c14bfbcd8a4bf758e34bd2b1c24bd09dbf4bc0ddfd4b93512f4b6d6dc34b6882954b5f6a9d4b2910104b1e8cc64b0b17e04afc19ab4acc39f24a95eeed4a8b106d4a5e59c34a317e1a4a17402549e6f54449e4f61d49bc48a749ad8839495110ed494f5f844940802848f63de748deb89248d7a10748bfad1f489c83da489c205a48893a7a48766c38485dd2f4485c9f6d48467362483877974835e4c748306b36
  | 6, 12 => 0x54083c6f53ea4c3753bb615e5369589f531047ee530af06453019fb252f4755052a8283252a0a695529e822852956753528d190e5271ac41523a0432523132df520488e151fd3c0851f7358851e8b31351b66bcc519642d4518f91b0517d7ba5513d259a511c31a551061a4e50e013e250d4f56750c4eea250c3ef5750c1449050be3ba750a8ee2650a1f4165089c67e50850d53506331985047810c5035830b502e59365010045f500e0ced500551fb4fc22d234f91b2c04f8270bd4f6187a34f5e06b64f30c9084f02de604ef8de214ef8959b4ef442cc4eed922d4ee4194c4ec2cf904ea895504e55cc234e432b914e3b60b84e2b60a64e2abdfa4e24e191
  | 6, 13 => 0x599b5cd9599af959595c01585951b0fa594d5d8b590d640858ebdad658c26c7758bcfd2358696f1a5861fc1b585efc9357ffc75e57c70ba957c0de27579fe6fe5792d96957668ba9574c20a456ed9aa356e41be256e2981056c687de56a4b3c2568d2d9a5687e6f6566b1bc156549b0b564b9c65564852af562b742b561c955d5602fb7755ef485b55e4b04755e2e1dd55e2737255e0db9155ca4cb155a88e4555a644b355a052385596d2f15593a3e15566e4a0556313d0554216e8553bf73c55330e29551853a954d1b95954cec98654c60674549b1b255484394a547dc9d054703f9a545d52c4543bebcb5436944f542d8081541e5a6b54137463540db023
  | 6, 14 => 0x6059dc2c602b4efd6025ff52600ea66e5fe914595f6753dc5f3c4d2a5f19c6fe5f16df6a5ef5cfdc5ef1e7595ebba2bd5ea19efc5ea128205e7c02515e671c3d5e61ee795e2b19475dff2b7d5df3ef075ddaf5dd5da858db5d78b3585d62c3ca5d5c98e45d43ac935d0117be5cb1fe155cb15bad5c63d1545c6222725c5e26a35c295d7e5c223ef55bf88a055bf22aa55bef0f945be80f765bdc1f875b8793a55b7c80385b7b70ef5b754b405b3d49975b3a74b35ae6463b5abe5d3e5ab6fb955ab12b455a9868025a93f00c5a8a3bc65a86c1f35a809f925a7715a35a6370cb5a4e7d855a4e17235a4b21315a092ea559c1965659b717c959b58a2c599bd1b9
  | 6, 15 => 0x66ad06a5669c157d6695e67466958d186679c7696657dbca664a7a6266489bce66427f576621c705661467a165991cab653d59ad65333af365323a90652df3b565211ccb64f682fa64eb33636485ec14647dadf5646664aa6462503d6431f4e3642e78cb64182a7d63ffc8c8637dd55d63768884635e23ba6353f6db633f992e63260d576307a40662fe841462facecc62f6c82162df334c62cd6ef362afdfb56280cd0862745f0862542256624f98b062252c89620312fa61f98eea61f8c59f61f432cb61d813c061d2147161d10040619b4dce616ce46c61569aac6148f8a260ff6ead60d3b40660d1e52660cd3cfb60c03ec660bf5e9260a05d5660651d3a
  | 6, 16 => 0x6d0914066cf5ccb46ceb68816cc4a4a66c9beed76c9bee1a6c76c0d66c6e52b56c42bd1b6bf9ec0e6bd59fbd6ba80ff06b8c66a06b65a4756b577b6f6b467db86b3ae2d26b2ed6a86b19de816b10eb7c6afa766e6af671c86abb071b6aa7ef636a9203336a6f8f936a53a82a6a43c72d6a41da9a6a330dd16a145e336a110f2369d2b22069c96c7669a24dc169904ec96985e8406979fa496964fcee694fe0066933e5346933e3f26908e3696901b0956900e5a068cda02c68cacddd68aa067968a541fc685e82d8685e1f5868501c3268461750683c16056802df8b6801e3a067c1c7c067a812d0679fe64567943d2d670af13866fae65966fa535166dfd5d5
  | 6, 17 => 0x729bb8df729aab25727617a7726fa8167260a10d72533a2471f814ff71edc9b471eae2a171c830eb71c26aee719eebb9719491017187253f717dc80d717871f67161940071375cf9712745e470f3d6c370dafdcc70c44dfb707c95e2706d87867067c3be705552ed703bd372703567c2702e54de7020915d700759bf6ff251476fef46446fc7ff896fbb208b6fa458616fa28b5f6f78a36d6f6df09b6f6d3b836f5cb9626f56000c6f1a55966edeff986ed9c4e46ec210d36ea5f0f16ea242546e8795176e3cbd376e37d0896e26ebc96e23c2316e17d1956e0be69e6dee4efd6de07b1d6d9b8b716d99e3766d8dce8f6d7ff5b76d6157a66d3c07ca6d270709
  | 6, 18 => 0x79930e217983717d796617bc7906300478eb4ea278c5d43478bb17877893b29f7884070a7881ea567871eb027846fe1e783718837811804a77ea519077b8a90e77b8364777b7744a77b3348b77a3bc5977853431777fa359776ea3ef771d883f76efecef76d1b7e7764d3db576366551762fdcec7612083a760c983b75ca695375c79d33758f5f707558fceb7553af9d753cf35a7530cde27500b5c574f48aa474f4401974ee51c674de7a2a74c2296c749ef628747191077468c9e97429a63f7427dab4740350e473bccf0273b8d2a57397d8a37394c31a7376c82573733807735646927347bd3f72f3ad0c72ef6dca72e2889272c80f3c72b0ab2172b07bb9
  | 6, 19 => 0x802345677fee1e4c7fe779b67fe5adff7fde7e287fce30dd7f9eaafb7f85c0f17f6c39c97f39b5777ef95b797ef3c48f7eed42a27e9539ac7e81c17d7e6206117e1ba9fe7e0b5af17e0587877deb3b0a7dc9af8b7d9e80da7d9ac7197d91eaef7d910eeb7d8e09817d53438d7d384bf87d3586167d2a7e0d7d1d729b7d05f4137cdbd3737cc585e57cc4a8e57cbd30387cb729807ca423e57c46929a7c3bea8e7c2cfebf7c19cf5e7c19adc17c11c9137c0b4faf7bff951e7bf5141b7bced1fe7bcc9cb17bc0abe77bbe6a0b7bac5a4d7b91d9b57b8c8bd77b82ad087ab6d2f37a9238007a87b4b67a6dda387a3561e27a2fc2bd7a2c697b7a08b58279bf63cc
  | 6, 20 => 0x86c5e43386a45425869e9388868c465186742cc88631c9ee862496c985fc826c85db746c85c9197885c8a9d2859ab80e85914ab2855f1e9d851fac48850d657484fccbd184d9857284d00c9084af71708478b15c844bb4968447ce418436cdab8409823583f7869883f3f3e183d0876a83c77e25837a8c6f835cad80833bb76a83379cb6830c22a08305193682e9741b82e41c9182e39b8d82e0d99d82d62f5382a09260829b4482828dbfe6827dc35f827042b7825aed0982365e06823172d8822b305582226c7082064d6581e7108881c88a6b81c63784815a80c08105542780f8b9a0809d8bd080854553806e86f280673a19805e398080565904802d1747
  | 6, 21 => 0x8c1460558c0b847c8bf41a728be973718bca76798b5f517b8b392fdd8b063f438ac722528abc5c998ab797c68aafc9a98a9b7fbd8a999bd88a94f7588a923fdd8a8c3d068a899afd8a6367f38a48698e8a34206a8a19a66b8a18015f8a0d56918a0cff1b8a082a0c8a072a0589fd17fc89f2d53c89e67e4989c7895789c48ae389b5563b89a5e41c898ca06c898accc68989ed48897f77748967a231894db45b893bf9478926d56e88ea9da388e8634588ca1c5e887d18358866326a882b946788236c22881f883d881dc30087f423ac87e468bc87df55f687d4957087bf72e687949d3d878b217f876d96a2875d8dfa87588f0986faff5386f928d586e020bd
  | 6, 22 => 0x94702243946858b2944b70029407277f94050b5b93ef140493cf8c9a93cf058993b5241893a4b7de9391693f9379b613936b4ccf93545b7e933e566a9336b20b92d7b04192bcafa392a69b20929e518d923f1d34923c27779235fb4e91fa6cc891f1d4a991e08bfd91c8f6dc91bfc00d91b7be9b91aab75291a7fcda9195c5109180cfe5910f034b9109a4ed90fd842490ca340d90b22092909f891c907e46e09070b4e6902d5b0c9017135c8fbe575f8fa992648f85af878f508dfb8ed322e78eb68c1b8ea6b5408e6a85208e5524f68e551fef8e367cb48e33b70f8dbd13c38d5005f68d19fec88d017e558ccbebba8c95ff338c71d9eb8c5ded188c4e5655
  | 6, 23 => 0x9a7a136c9a755b399a75201f9a73ce1d9a46c5a09a3f78c79a3877489a242f0b9a2379f89a1b2fa29a1426359a00616199f8754099dcc0e899bfb86499b6c0ac99b55a7a995c945099506af69948570d99428cac990fee1798f40dd998cc033d98c09a86989e81b2989e6068989d0be2989494db988945899877bfca986a371a986a0d90986997439850fe7c984c5d269821f39697fc98fa97fb5d6d97d7cd8597b5850597a7848897731b29977305c79765f5b2972a7c9e9700aca196e6aef496cb3bbe96c6fbb896b0156196a6d9b1968e174f9633807a96053d6d9602e23c95ff0e64956a18639539ce07952c8db49512da9694ff8b2994e4557d94cfaf27
  | 6, 24 => 0xa16e2d7aa105c1d3a0fdb8f1a0f3d190a0bf761da0621310a0439bcca00166119fdf0d1f9fd0ebae9fc52ed49f9759039f8ffee79f8bf6179f6f64749f64b6dd9f45737c9f3f73b09eec85b89edb04289ed629319eb63d339e9349219e8fd2759e6d44789e667d3b9e31fd9a9e31851a9e284f369e124e369de8b6d19dd43e3b9d97fcbf9d80f9859d7bcdae9d7ba7379d70b2ea9d43c2f59d2dc9869d13f6189d00bb7c9cec72299cea49f89ce5d47b9cdd57e49cba38e19cb6f3629ca53e2b9c7ae5fd9c78d10e9bdb9f649bb152c79b9e2db89b32211e9b2e8e1c9b2d96d29b28a1029b1ed1ab9b1d55ff9b05ece89ae0eead9acf55cd9aabf5ff9aa5fe14
  | 6, 25 => 0xa721d0fea70ac69ca6fdb0b0a6c15be9a67cc57ea67b8ad8a67b7e5ba67aa075a67a2a40a67660b6a6512ef0a63adfd7a6362bc6a5e97fe6a5dd8462a5d8cde3a5d0888ea5a4c174a5920b3da57b302aa563ffd6a559eb00a53dfb8ba5363430a5161f87a50ffe15a4f88760a4edb26fa4dcd0c5a4a32ecca4a314f2a471706ea4647bb4a43b8d1da4286187a40dadb4a3f6237ba3d1f1d9a3bebcf7a3a18184a38ce124a35e7beca325f6f2a2fe6bdea2cdbbd4a2c2dc51a2c09647a2b6dba1a2b0e52fa288d593a26ad458a250696fa24bb082a24b11e5a23df4fca23d017fa203d315a1f925aaa1f7c6eba1ca3707a1a9f5e1a185d9f4a17de470a179e80b
  | 6, 26 => 0xae9fe7aaae62d9dcae2b1c66ae295cf7ae1e8aa7ae19e195ae13b28aadff3d25adce0d63adb569b6ad935003ad6bb110ad683624ad4fa0b0ad341088ad321a25ad2e8621ad0aa4ffacc1db01acbccfa7acb5c879ac7528feac6e8ea3ac420587ac2b913aac0f40dbabf3f16cabd8c14babc63c4aabc3faa2ab8daff3ab894d78ab769df6ab6850dbab623d61ab45d184ab272e49aac7cedcaa6ee141aa49075faa0ec716a9dee94da9d70228a9cd1272a9ca5d47a974a9e9a9519131a94a4e01a92ba246a9060c56a8fc3611a8f12ebba8ae8c7aa8a57f0fa8a51b8fa85bc329a852714ea82b5118a8272991a7ed6f8ea7d4af1aa79a5a4ba784ca24a7828b06
  | 6, 27 => 0xb672cd1fb662a39fb65385efb61c7b48b5e4c215b5cb4dddb5c8c49cb5c065afb5b728dbb5a7ca9ab59b51c9b57273e1b56f6ff7b56939b2b518b215b502db71b4ff5fc1b4de2b96b4c87f1ab4c3263bb4bc59d7b471a8ecb4470850b3f7ae0fb3e649b8b3e4cedcb3c60d95b3c56df6b3bfdd1eb3932fc9b391f474b3727226b2ff7c9ab2f6302eb2f5cc43b2d43ff2b2b6cec0b2a5b051b28bb0b1b28b7570b2754a90b25241ffb2423c85b21a4f79b1df29c0b18b9460b17a8089b13ad2fab11eb3efb10f849ab0e7594fb0e5bad3b09385d9b088540fb04c36d4b03d9a79b003ef78b0017662afb701eaafaa5e35af8b9ab2af419ec2aed7c9d7aec244c9
  | 6, 28 => 0xbddc8ea8bdd3255ebdc9150dbdc4ba14bd8185cabd47c05ebd279bb1bce99c86bce43c08bcdc5aeebca229f7bc90bd9ebc61a53fbc411b58bc0704cbbbf07120bba2eeadbb9bc1d8bb6a3f85bb646cb8bb2d7c67bb1d91eabaf19ca4baf0f0f2bae543bebadb3d3dbacb097ebab303a5ba9d4a84ba3a51beba27d8f6ba258489ba179ccbba04a7adb9deba9fb9d224b4b9c71582b9a2cd71b9a2143bb99d485ab96982a3b9653685b8d1ed15b8c66859b8a93be0b876e661b857a0e4b83fcee3b83f5e97b827c90ab7cf5a5ab7a6ec74b7a34e00b78e160cb78c9412b7890510b75ec621b727f4b0b71c01a3b6e926d5b6e03558b68ff8e0b683eb3fb67a31c7
  | 6, 29 => 0xc44b040ec43af018c40c756cc407cf48c3e053acc3ba7026c39612acc382c3f6c3769d6cc36c3c6dc35954dac34bafe1c3416dabc32e710fc3248b03c2fdd6a6c2e48deac2d474bfc2c9fdb6c2a9ff34c29fd9fbc2925cdbc28a9bcec2664afbc25f196dc242849ac231b1bac1e94286c1c5ae3cc16c5dbbc1321eccc10820e4c0d5ef5ec0d2e675c08e0b83c086eae4c072ccddc06570b4c060a091c05fca4bc05f002ac053bd09c031eb0ac021bcacbfdf70b3bf9dfb78bf816672bf670c20bf3229aebf2d6492bf26eda8bf0d5617bef52a4fbef01876bebdac39be947c9cbe7219abbe71a980be5dd877be50dd89be3b277dbe1fb40bbe0fdd30bdf6ef2f
  | 6, 30 => 0xc9d2b41ac9b77f35c9a48f34c9a04d89c9995479c982f57ec927a5fcc905f542c8d7d18cc8c4a19dc8bf4a13c85c5a86c84ccebfc83db92fc82f4de5c82e7bfac827eabec821000bc803b5f7c802f5cdc7f26d79c7ec199bc7e568fcc7e0e7bac7dbf01bc7d9ae6bc78b1b86c774de40c75cace6c74c71b4c70cbdc8c6d9d59dc6bad77dc6a1fc21c6985151c688a353c678c625c6759e3fc66e6a76c6655b7ec6396702c61664d5c61001a1c5f73f3fc5de625bc5da7935c5b9abaac5981038c5864927c581faa7c5555e0ac539299ac5289d0ac51e1032c4ff6cf7c4fa9fa4c4f73dabc4e522b7c4cf80f1c494cdf5c476f1d8c463a5e7c45ceeffc44d7d6d
  | 6, 31 => 0xd02c02fdd017b26ad00fe3f2cff0dcf8cfa211b3cf9bb897cf7fbdc5cf64d69ccf54d149cf4fb688cf3e0690cf352890cf1a0d6bcf0c8813cef5df0acef11a8dcede8b52cebb2c51ce9808a4ce7f292ece3c3b98ce1b7673ce174064cdd7dcebcdd66c68cdc109aacd9e8e5dcd917726cd8a0110cd896b22cd83bbb2cd816370cd736896cd5adfe6cd42b059cd1693eecd150e54cd12cd33ccd06390cccf645fccba9725cca6c8e3cca4e94fcca3c6c0cc7c4c47cc5725a4cc3c097fcbeeb71acbd47cdacbca4503cbbc7701cb9f62becb892c67cb6380c0cb3a2a9ccaf6822ccad2cd7ccac18e86cabea723ca9ff16eca98c28aca8a1b1aca4f7331ca1c26ac
  | 6, 32 => 0xd7bdabc7d7ad6c91d771dd44d768dac7d764186ed72c0a8ad71d74b9d7188a8bd70f7d20d6e31bf5d6c86e73d6b96017d6708a27d60605b4d5def780d5bd946ad581c8ddd56cd950d5382a44d5246a9ad522cb00d51552b6d50de964d4fb332dd4e990afd4e6c38fd4c97f4ed4bc46b8d4aaefdbd463aa26d45329bed43b36d1d43a869fd40cb338d3de1d0ad3b31b3fd3a848b6d376d5a4d340e666d3404c27d30d2cddd2ea2126d2d73417d2c21289d2b96d25d26793ced1cedd2bd1a9def0d1a71cecd1a35400d169122dd14972cbd137b9e5d12e4650d1201d4ed10f4ee0d102e522d0deee00d0b980b8d0654d0ad06323bbd061f1fed05ce7b4d03e9575
  | 6, 33 => 0xdf1d5faadf0bf36cdf00d00cded49736ded18057dec58a14dea5caa2de8fd1bdde82f114de552fb4de3480bcde12dc87de090f9addef94eadd96599edd3fccdadcc9e4eedcb9649cdcb029fddcabfa9fdc823de2dc7db09bdc7812f1dc5f009fdc45170adc419fd6dc240b61dc1ef069dbf2177cdb7868cbdb4e4c30db2bd912daf27568dad178cbdac0eaacdaac24a9daaadca9da7c516dda79ff87da72375fda4ef925da3a45c3da383ba1d9f9fb5ad9bff72bd9888b0fd9438228d931ccedd928b8f7d8f8f86bd8cdfa07d8b4a5dad8b2ddc3d8b2730dd88beba2d8886d67d881c8a2d86789dad861c682d854d217d80ea6ffd80e437fd7ebcf23d7c41998
  | 6, 34 => 0xe5e8acc6e5e1e3d0e5b4834de59a0f94e580f6c7e558ccf6e531ec8ce5298d9fe5219532e4e77aeae4e004dee4dccb30e4db98e8e4cca1b0e4b86ca5e4921c69e4658fd5e428f53ce426eff2e3e78c6ee3b03040e3ab8912e3a24268e385415ee3474900e32f3585e32ae4a0e32657e8e3259c4ce3188785e30daae8e2e852abe2a54084e286ce74e2796c3fe25da1a4e25047c9e229db2fe1ef8d84e1d241a2e1cf3bdbe1bb69efe1972e07e191d67de18978a6e175b772e16535bae15037dae144e55de11eaf07e0c61494e0ac2812e0ab2ef7e0a3faeae07da9cae03d9a2cdfed5a42dfd9f7c4dfcd1ae9dfc26d5edfc1a3f0df6d084fdf3a5626df25f118
  | 6, 35 => 0xeb4105edeb3a7871eb38aa07eb2014dbeb1dc141eb0ff893eb0c2808eb01a236eaf14d09eaea0956eaba41bdeaa435abea8f3ff2ea817e26ea8142f2ea5a1b5aea3b6269ea292837ea175907ea11722fea05bfe9e9f08e5de9bc24cae9b06a39e9a86fe9e9977a78e987f37be9878ffbe986d3dae95e0499e94e2dbee93f7182e90b3c2be8fdfbbce8e71d13e8e0fa4de8c491c0e888a015e84ff7aae84ad1cee818fb10e803160be7ea3437e7d92a55e7d206d0e7b9e7a2e7a88687e78ee5d7e7772d12e75e9919e7534568e74469afe737c560e7295a16e70a37b2e6fda466e6f28cebe6e625cce6b05e4ae6894124e66efa95e6548af5e61f2312e5fd545a
  | 6, 36 => 0xf0b1e2b1f0a47b5af07a1c88f073514ef0657efcf0534097f04b2435f03c0e65f029067feffcf153efee302cefd5c5d9efaa1ebaefa3d3ceefa0e95bef8bcdfbef7727a5ef72adffef43f566ef360608ef230076ef0690bfeeeae929eee5ea16eece62f3eec41fbbeebf023deea00210ee7a2de3ee3860b9edde2a89eddb106dedd76c01edb5bad5eda9668bed433d60ed0cb8c1ece8a193ece56b8beca9c49feca38f44ec7dd43eec7b5624ec7ad520ec706f5aec54ce04ec4582deec38603aec2eb825ec071a80ebeb83dbebe74499ebe6f41febe6909febdbfc9cebcd0daeebcb1564ebbfc3abebb11d6beb9cda82eb813c55eb6fdac3eb62be9ceb43b91f
  | 6, 37 => 0xf67a8a2ef655ef49f651dac6f63f1df6f616c6a5f60718b4f5e86244f5e1ee15f5dedc51f5d234d3f5bcad07f5a321c0f593b70ff57bc77cf524d58ef5062225f50417c0f4e2c436f4c44cddf48c0b96f47c480af45dba1ef45cb574f438a8e1f42c8a9bf40f5ee7f3ffd669f3fdf5e5f3f04738f3e387c5f3d87690f3d41ee1f3cccdd7f3a41808f39b8657f38a0ecff3613bbcf34f20c8f31f3848f30a0b9bf2f5accaf2c96c14f2aa959bf2a4ee29f27fefeef25b3195f23f7728f217ce78f1ecc207f1e546a5f1b4fc93f1b3eecdf1954d76f1856a2df17ba24ff1750596f154550cf0f0c939f0eaddf9f0e7bbcef0e7584ef0d9e08cf0d13919f0ced0cd
  | 6, 38 => 0xfdaefc54fd6c36aafd3b5006fd1b3c1afd0ce8b8fd03f230fcfe9696fce56d7afcdefff1fccdb276fcadf0eafca0da56fc9650dbfc813e75fc516273fc48bce7fc288677fc21fe12fc1eeddafc0e113ffc088c6efc0219ddfbe0cb8dfbada907fbad3a51fba745e5fb68e8e7fb4d8fdcfb0115c7fab92dd7faa8ad91fa82e9aafa76e4f5fa6a5cf9f9f0906ff9eba6c6f97d0fb9f968c486f96637a5f94acfaef9449ff0f9438948f9384510f929c71ff927dffdf924ee16f918e94cf914bcf6f90db724f8ec1d6ef8c1e021f86e0c57f86a8a06f86377e6f80f1b91f7f93ea9f7ecf38ff7c4369ef78265d8f76ef0e7f759dce0f70ef34ef6e568f1f6b599a4
  | 6, 39 => 0xfffcc33dffa69ea5ff865b00ff834111ff6a265dff64c4c8ff10f3e3ff0e11aeff0742a8feea38f9fed296a0fec73b3afebd5361feb509defeaeddbdfeae66dcfead6942fea5e50dfea4e05efea2afbffe357a27fe2517e7fe1a8c19fe162c1dfdf9659afdf4a2a0fded9a48fdc431f8fdbb42ce
  | 7, 0 => 0x5406a460533fba6051978250505d3fe04fd9c5204d4175504d064d104ccf7f404bc825a04b2361a04a90eb5049bd0020499b2c1049279e804715e16045b3bb60444b4a6043d33b9043b15610431f9f9041767240405c08203f53a5403e0152903dc30aa03afd08103ab041403a7026c039a82b7038d424b035e924b034c940d032a4244031029e1030734c50303805c02f557d502a36d9d02463e47023de7c80229321f021c91d2021bff8a02038aea01f1b64401dfe0b301c59188018e690b018e0d150167dd25012d94cb0129179e0122554d0119d7e10118105d00fb7f9100d64fc300b3cbc8009c45e200868fed004c39f20048bc1c00251438001528ba
  | 7, 1 => 0x87d456408497536083884a10828fed70821c8800814753607fc058607da1e6a07cbdfd107c8d1c207c6446507b8fe0d07a1618d07983db60781522d076e1a640749d9a50748e9640742b3f4073325e00718331806ffc3e206fb121506f34a7f06f1638606dfafdb06d1977a06d133fa06cf00e606b6b9590694c235068d4b1306864c4b067d0e0e0674bcee065df0bb065b88aa0630c5f60621f9fe0620bd3c0619093905f6b71805edbb3105eac08505e2e7ad05dba0bf05d69ebf05d44a0605ce81c405c6c8a205c3362705bda34a05ba4eae05b2eac505ab6a7705a69430056caf3f056c7bd70560aa7205575f0b05564430055450540548197105458734
  | 7, 2 => 0xd1a20270d16ec7b0d11308e0cfdf2310cfc73dc0cfa5d480cc9b58e0cb688200c9328990c8332110c3025590c2d1daa0c1f09b30bf1fbec0be24b780be15d200bd38b9f0bd16bcb0bb7522e0ba8a9e60b8384290b6f2f220b66943c0b5d6d290b54099e0b37ae2f0b2284d00b1b29f80af1588d0adb1bc30ad79ab60acc9fe20a9cd3050a75aa570a5a70930a5730a80a4a18090a3a77c00a3643350a2632930a200d4a0a0eeb570a02080a0a01adfb0a01651e09f0a3aa09d0162a09bef7f609baeccb09893fdf097080bc09646595095806c9093db6800931d26308f2644d08ea402b08cb9ce108c04d1d089d45b60895d519088ec9d50883b66b087d940e
  | 7, 3 => 0x11209b47111b2bc01117f30011073eed1106610710f31c5810ee5b2e10e7a1df10e53a4d10deced510d0ce6c10c7913810987933107e292e1056c74b1053c684104dd56b1039159510185546100c90470fde34ce0fcf05c80fb89c5c0fb172a50f9f8c4e0f8e768b0f66eb650f634f260f5e8c8c0f52f7e70f27162b0f232de10f07ff480efbc6a40ef2837c0ee8d64b0edc5dff0ed4fd100ebbdfe60e996e460e8ac5720e6cda8c0e68f5ce0e677d710e61175a0e5db1a10e5b61820e5a0b6a0e4d53920e41de8b0e2d6bf20e2d42160de54b1c0de050250dcf7c3c0dcca99c0dc96d950db5e3d30d65c86f0d597c660d4c56d90d4b6ee40d31a8270d2f75e7
  | 7, 4 => 0x1523fb761506cbab1504d07614f4acfd14e6f9fa14e20fca14de34e714c5e08914c596e114bee2c514b7c4bd14b70344148f3e3a1484e41f147805fc146907d91460b592145be6f1144e72bf144ddb3d143e0bed141f8fdd1410a8211407416d140467c51403db2313e34d8013d9ce5213ac2e7a139e8f96138bc72e1345c7c513422a8c1332ca01131100be1300569312f08f4312e6d71512e220cf12a5b21f1290fb0a1288b046127f9ba2127639491272468512566747123c51ff123727b51231c29f122fef111229efcd12243e84121c610911e861ff11c9fc591194d57e118931081182c6e9117544351168de381158bc8d11472389113c00b61122031f
  | 7, 5 => 0x18aea8d4189eabce189b54ed18917f94185ae16018469b1f1835d1c2182077a417f65a8a17f3f6b617e17fa417d46f4c17d145a217c4103717c3acb717bc9aca1798af28179785341783d36c1769b970176707ad174d9b93174bbe081747ce401741890b17345874172babbb172845b617221cf7171ccc75170706f51700e99016fc749216ddbd6216c7550716c4ecbb16b9f9ab16b303a416b0e23816a0d74d169ead13168319a41682538b165fb78c1646b72d163199b2161b607615f53f9115e5311a15dbd96f15c6dbae15c5698315c44f1c15bf0bfb15bd024315b2eedb15a6003d159152e71585b988158342ca15460aa91543e685153d41e015303b88
  | 7, 6 => 0x1c54452b1c4d29c91c4743d31c37ab3d1c0377111c003a821bd07d241bbc3d0b1bb8628c1bb5e9021ba767941ba123781b9b06e31b7a5ef31b6db4001b5b3dc21b5aa7ce1b0c122d1b01564c1afbbe891af080381adb9ef91ac426e21aa6dcee1aa51f3a1a93f4c61a8db47d1a76b50e1a6e7b241a5d9b581a35d2ba1a28899f1a1dce311a190bd81a0c6a941a0a201f19f32afc19f1274919ed676819e4b47719d6e25419cd5f5419c5f3be19b45c241999832f19991faf198257a319729319195e48381958781419570811194a9f6819324a89192ba83c1929fab51929e7ae19264f94191c880718f7b2bb18f4e10a18e3923218da7e6718bc18ae18b26e22
  | 7, 7 => 0x209a73f820902b1420814bc420789fce206d00e3204cfb9c202b40b22007b7de1ff8840e1ff147e71feabf821fe205301fcef5c61fcadddc1facd7a31fa9a8051f8166861f548f781f4ee6cd1f25c4b81f0b1e651f042e841ee268961ed2c8e21ec8cee61ebc9cbe1eb95c831eb6431d1ea89fbe1e9a33da1e99e7201e6e6ef41e4ab73e1e4065cd1e33ca591e30d5a21e2f7dc81e12f6b01e0058df1df5c4f81df4fadf1dd9276e1dd2e05f1dca328c1da4e0dd1da47d5d1da432d71d9ebe2f1d815c911d7550671d64beba1d5b21981d3d14a71d2dd9201d1ff9bc1d1f2f611d134ea11d0c61251cc999b01cb489161cb356241c9476741c71cf231c5f5660
  | 7, 8 => 0x24456284242a74e0241f0d4c23e95a4623e4b78223daeaff23da46b823cc8ef023aa133923a8da9423a5adf2237b121b237151092354fc2823304577231c4f45231c20292305e8be22f84ce422e3617622d42c9422b12ef022b0f35f22a39c5a22921ee522880a072272c85322670883225227cd224536c422397622222f0e92222ed71a222a6a2d22278b5b22272e9b221a04bf21d849a221d2836121cdfa6821c1edf721c06e8b21b3b5422197efbb2192d9872185dc3721701c68214d3e85213b829921203ea3211bb9722118d8ca210940e42102b3f420f9197320edd6ff20dc7ec920da045020d5173220d4f75e20cb0c8a20b6d82820b14afe20af84dd
  | 7, 9 => 0x28fd6a1228e8dcd028ca225b28c6e80f28c3a7c328a66ed7289b9dc2289b69732898daa02898a3ce28945103288b1e252885da4d287632fc287218b82841fab02841347c283fdf072817f98f2807443f27d6d48b27c003a927bf8f0327a7a87827a744f82787b39d2780a55427139b38270591c126f8f64c26eccb5626e77b1b26c5b4ad26b7a5be269d3fdd2693144426817b75267e1cf22650933426241989260a0ca42608b5c725f87f7325cd4ba525c7bf3b25c7b42e25c5d19325b7586925b30c4225acd12e25a675cf259918d02579079a25438452253426f525305a4025029ba324fe889724ecb71b24d5ba0324a4de902495026c246f838b246a0b8a
  | 7, 10 => 0x2cba5f7d2cafca952ca922b82ca409f32c9c3fd02c7ebae42c60eef42c13df762c05dd8b2bfc03b82bf2514b2b8e1d652b75f64c2b6ed4d42b6d142c2b55b7142b4d82e32b49a7652b3e9fc02b3290202b28e70a2b0c54332b0a62b72af61e482af131462ae3339f2adf7d9b2adb479b2ada82fe2ad101ba2abf74ef2abdab9c2a9ff2af2a9ac7da2a8f35402a861a0b2a58f1482a5553532a4d834f2a3c23122a335b0a2a2b48f72a20277c29fa197129eedcbd29ed257129ebfa5729e3d32f29c9501129bfe79b29b4905c29a9adbd2988c78b297fb494297cc0d4296be6172961a8832959c769293c0fd529368a862935e7462920d6ee291ac243290d7ed9
  | 7, 11 => 0x31cee67c31a56d9a319beb65318301a131332622312ec516312d295b3107d3ae30fa2b0830ec4ec230dd2abe30c2219f30b5147d308ead5a3082ffd1307c574130759d4c305bb512303cfc633037a380303462bb303247ff302f8f99301c9a442ff39f242fcef3112fc9c5652fa0d4092f9ebac62f94bcb42f8b2d892f70f7cc2f6289282f3d30c52f33f4072f32c7a82f0b22a42ee6a1a12ec3c8822e9e1f372e80ed852e51c96e2e46958b2e2cb24b2e28a2bd2e1d68462e1d06362e11824d2df428922df2d40c2ddbe4da2dcf806a2dc672312dbec5b62d7c8d392d704e7c2d505d862d4ca52a2d0b08af2cfd4cb22cfaed672ce31b062cd48a3e2cbfb75d
  | 7, 12 => 0x355b4b1c3553e2253551a029354c0f9d3545db6c3532e67c352c5e17350939373502d30834e70c1f34e1be4134d143a234b61f7934b3dda734aeaf243490cfe2349084c7348ee9a33465f32b3457b9423443b46a343193183430a835342d343834120add340c055d3403b3df33e6190833e3827633e033d933de028e33dd028433cf303233c30ca233b8069c33b3dc6c33b2c29e33addc96339bda72338c9ad233715e5d3363921e33598140333fecef332b6cf033102a5c33036e7132e95e9632e8732132ce840232acc09d32ac8e8132a1551e32998b1f328aacd0327951d13276ea7c326f6bb3326ca84c324b67a532384dea3209779031f3ad7631eb022d
  | 7, 13 => 0x391f6c3e3914fdaa390be2c0390033fe38fe1c8a38f9f1d038f267cf38e99df938df448338c12eb938ab9cc138a3c14a38a186a63893beba386ff292382d8f7738212d1c3820bbd138168c59380acf453805db1037f131a537ee33fe37e0dee137ccf07c377cbc0b376a4f6937586489374701c63741f84c374100aa3732bcc537223166371fff31371be0213715fedf3705054136fb12e036f8386a36f2504936e3dc9136b1e5413696f08336936f683689124b367a2d423651a62f36374b243622fc1e35ecbe1335e7bfcb35d968a535b7db3a35ac22d8359ae37e3597574d35970f0035937adb35907712358f846f358231293574f6883572de9c3564cd08
  | 7, 14 => 0x3cdef75a3cd54ec73cc98e253cbd1f853cae1e923ca6a33e3ca2e1bb3ca233863c83af333c7ebbf73c7bdb083c771e663c6f81ec3c5378da3c359f823c32dd7e3c30dda73c1fe1e43c08061b3bed95723be2d12f3bd7674a3bd43d0c3bd23dc43bd146853bc37a773b6671ed3b62a3043b58f2743b526d153b2e08403b2de7d43b276b4a3b22fa393b2187373b0ed6ec3aefec363aafb32a3aacf3523aa265f23a9deb413a8927f03a8916763a7f2e333a78ee1a3a76f99e3a6f7a973a6469623a5868a13a42a8d23a3459363a2a98543a1fbb533a046aa139f7320a39f5ae2a39dd3cad39c5c57f39bb472c39b92b83398f9d1e3977cb6c396a8d0e39533e76
  | 7, 15 => 0x403aa2ec4028fd2e400633023ff414543fd81e2b3fd092c23fc6f07c3fc3ead63fbcee743faa646c3fa813f23f9ecc103f8a32283f8700b13f73c4e33f633f803f5b35893f22749c3f081b8b3ef2c9303ef1fe203ee60e733ee1f4db3ecd3bd13ec4f5c93ebb1d233eadf8b13e94301c3e82574c3e686bb03e5c394f3e51fe3b3e4585ef3e435d163e41d5433e4191e33e4085f23e313e683e294fff3e24e9a83e2424c43e1d41303e098a5f3e066e433e0296363e0108f43dfae3b93de6cc3b3dc8296e3da22b0c3d7b3eea3d71fd593d628f123d5db2783d4337b83d3aa5663d35d18c3d2f89cb3d1bf2473d1bc8603d089ab23d084ce73cfa499c3ceaa231
  | 7, 16 => 0x44b057b64488eff64477af8f44657deb445383ff44333198441595d643ff470e43f9671443f8662a43e74c2043e12dec43cf42ba43a70ae543a5743a439448cd437f917b437daa7a436ece874366279843546aa64353c81b4348104a434424c54340b35a433d1981433b59b6433b4bda4333844443320617432efcf84328f2a34313793942fc4e1d42f9159c42b870d04295a5d34276fc5d4266f78e426233c342468d62423f8f0e41ff453e41f4dbb941d7fe4d41bbd4fa4197cdb1417f83a64166f9f740ff75b740fd5c8940f26fdf40eb971d40df8d3440cbd03b40b04b79409b99ae408655d94084ee6b40811af0407cf673407036384059ba2340424a12
  | 7, 17 => 0x485d290d4852601f4851f9d2481a95e2480d5db04804f0f947cd22e347cb8d6c47c0936847a7bf18479da6ee4798a982479295b9478d5981478ce50b478cd288477294e6473a6d9247308869470552fe46da15bd46d9577146bc259e46b0993046aab0fb46a5aa93469f48884697f60b4695e7ff46916da64646e00c463a0f174627591b462698db46090c5445fe127745eb319d45dd1c1545d1eda145cb867745bd00e645b799a445b5059c45b2bcb645a4de7d459ded53459a7aba459243c7458c1b08457aef8e45661be6453f5dcf4537017e45361a9f45256a4c4516de6e451526ee450fbe904508ab244500b9cc44efaef644d8eb5a44c1894744b0b53e
  | 7, 18 => 0x4ca255224ca0b7c64c9ad3b34c9701104c9111bc4c67229f4c5afc6d4c4a69b74c43252a4c3eeeff4c36b62c4c1021324bf87aaf4bf1bf454bd380b74bafb81c4ba712b84b9e16244b9c124d4b9779ef4b8ffe384b8ed0cc4b5abdb94b5a26174b550f714b45bfcc4b3dd80c4b36c4a04b0db7cb4b0cf1054afcfe734acc8af24aa301784a97a0934a8e4a264a74d1b44a28e1894a1e47444a07ce474a058ddf4a00efde49f3dd0149f1948249da573b49cea90a49c53bd349c137dd49b03c2b4993a7f0497e8ab74975d72b492a2f2d490997204904ab3748e7cc2148b7e81148ae4b2648989bb84894d02c488f5106488d5190486b9cc54860daab485e935b
  | 7, 19 => 0x50fcb6f250fc017750f8297350f73d0950c51de450b83fc150b78e5a50b3c18d50af34d550a37433508bf31550848fd65081680750429db5502c43f84ffb3acc4fc4320d4f961a4d4f91cd7c4f8a3cb44f84e4414f8264514f5a6fd74f47ef4c4f2308104f0a1a614f09552f4f06e9054efa29254ee29ddf4ee201a54ed160d14ec5bd954ebf4acd4ebdb7684ebb8e4e4eafe4014e5c9ace4e54bd934e3bf0d24e35806b4e31041e4e2ff7f04e10be834e0572e64de119ad4dae62e54d90707b4d7c1ea04d5ffaea4d5415874d4c66a74d2885244d20604a4cfebf194ce69ba94cd640494cd3f7294cccf8674cccc7944cba213e4cb2d9fd4ca9aba14ca53e9f
  | 7, 20 => 0x553e35a2553c0429552427a0550f9dbf550d954955073dee550243ad54d2808354bb116254abc921549ef25754920a80548e179a548cc5b5546f02b95466d4b054566bc6544a0d4d54476f5b5434307b5431b23f53d9ee5053d7bef953d6fdcd53c061ca53bbb74d5396465d53857156535d66b7535c33d45359b3fb53505252534cfb7a533c824e5337e083530dd69552f219fd52ceeebc52bef5e252bc8da352996d67528577355270f6e45266b942525dc762524975c85235795652322318521c231652084b2c520551e45200f47051fb152a51e1ba9751cea8ce51bb968e51ac9de25195f8445184204a517c49c5514705705134e6c2512bb5fe510295ac
  | 7, 21 => 0x5912cc1658fc5c9c58d6963f58d22a7a58c2ef5958c2049758b5a95e58ac94e15896b7bc58612ef1585ccce35852cd0958519a8b58431eaa58349b1f58227c715813abce580aba2257ffc75e57f1606e57db40a857cefdf257ce49685791f1ed578e50d8578258d057792f8b57607d9f574a3c075717228e57106ce85702d8b156f51c3656f3747f56cdee4256ca5f7656abf8c156a9dd1856991cb85679d04356713ef9566ffa00566c76805662f994565e118d5659459d56590b95563a36375611198655f8209255eaa36555e7a0d655e3586255abb40855a96084559bb9255589eea555825803557784d6556960a4554a307d55440dc25542c48f553eb09b
  | 7, 22 => 0x5de06f1b5dcd12ab5dcb1cfa5daaf8da5da3ca9a5d8ff6bf5d6c0ef75d51ec065d497aa95d470d355d42edb95d3d8c4d5d0bb0805d017f515cac192e5c90af7e5c8704475c8048ac5c7c04cf5c4617e25c38b4025c2c90b25c1326315c0102275be7e2d45bb9c0fe5b9966485b6d297d5b65fe7d5b5cf9ab5b5a915f5b3254e55b212d615b10def85b04d3015af1ba895aef23a75aed0b785aeb2e685a96d7c95a89d2105a757c235a700e615a69bac65a5f463859ff683e59da571959d8d2e559d88ff459d2e09259cb464e59bf3e1359be238759adaf26599774b7599470e75992e51b5982dca9597460c8596492c95962d806594545ac59196ee159166efa
  | 7, 23 => 0x62a89ff762a26b286290ccf9626ebcc062415fa3623567bb622d0e096213d29d6205d88361fab17961f1522361db876d61d2147161a5907461597ca76142d5686142791d613ec25c6108687260fd5a8260e5b79460dd91ac60d6c19560c03ec660a24bfb609ba710608a602b6088d7de607e89b760650466605ef7b2604d608560468288603fd0126013f455600cf9fc5ffed7895fdec53c5faaa4325fa624535f9b06c75f9930b05f8fd8525f7332555f6a82755f670a5b5f6459b65f43a0325f0fe0325f0d19ab5f04a3105ef7581a5ee0e9d25edb65df5ec7e9dd5ec06fb05e967a105e8b96fb5e88f3ec5e6f48575e6f10df5e6437225e33c3765e0044cb
  | 7, 24 => 0x66e98a0d66e015ce66c18c7966af1a9a66adcb03668dbd14668d820f6684cbfb667cc29c6678e44966759eef6673fe51667312616658320f6653a3d9664bccff664adcf26640f86d6625159d65f4a97965ecef6c65e0dfcc65c078d865c04ca165b8ebe5658fd573657f51666564da55655c4e5a653bb5a96539ae4665328332650942966502a58764f8c5f064e2b9cd64b5ceca64a8dd9c64a191dd649b751d649358f264770da46458335464499c7664477e04643bf4796438425e6430b85d63d0608263cf269a63b72ebb63a7e1b2639d7a8163965c28633cbe4b632c3492632afeaa63290d386317590a62ddcc1362d6318562bc2e5c62b4f35b62adb27b
  | 7, 25 => 0x6a74e7506a5991c56a3c8bb96a325f376a161b426a0f01a369ef6d5469da458569cae70769c1909169be6e3d69bcc6fe69bc6b2669a7bc726991695b6990974b69904ec96986998d697efa2a69658e9969627b626951e5e6693e0e7b692e7051692befcd69273a4168ff83c268fcf56368e92c4468e6746468d267d368badc8d688509b668832f49687dd01668750ab06868a6b76862f50768377a74682cfc416825d7e5680c1f1067f8c41b67d6a2c867ce572a67c3a34567b5e9b667adb0e3679e3ab8679c4559679b211f6793b30d677efbbb67796d5c6776164a676e5419676ae4a96742a7d3673418376724a5556722ad00671abcc3670425a966f87fdc
  | 7, 26 => 0x6e0b00166e09f0ed6e04d69e6df347416df0fec26dd4d0176dbdca856dad8e6a6da0e0b56d9f478f6d939a626d7663b46d75416b6d72199c6d6d63206d640ba96d4f0de56d42e0626cfa59176cd1684b6ccf66e66cca26066cb455396c7d36286c7b01ed6c6e52b56c6b07056c68e33f6c65454a6c64e1ca6c322b636c24c4ee6c2278c76c1a5a556c0ecbaf6bf616126bee9c076bee0e686be971366bd541576bc4a6676bb38dc86bad69396ba8875c6ba70ca76b8cb2cb6b8c42d76b824ec16b78b4ba6b782d206b58ac7e6b2632006b21f2666afb3f026af2f3f26af2ed266ad9b6196ad97ffd6ad5748f6accd4e26ac103f16aab1d2a6a8773836a7bb2e1
  | 7, 27 => 0x727d876d724e750b723fb1a1722f62307206812871fe46de71ece1b871ebea7c71d378c571cee00e71b9021371afb55271922c3d717d774a716f3013716f2dfd71541dde712426f570f6939870e8ab9670e3dc6970db175f70d14bca70cd5ae470cc31d47098f8c17096dd277090df7c7084376f70821bc67081a13c707dcbb8707543f1704a659070397887702d5a3d702759d9700bae0e6fee165b6fc7ff896fc727d96fc2e2136f9d17036f8affe66f847fa16f6d0f5f6f658ee36f53468b6f1f7e7a6f0608ee6ef35a186eec8df16ee6cf816edf7c9c6ebac4046eac48236e8795176e74d7686e73d1506e6656486e2ca2d66e22d0096e0cd92a6e0b48fc
  | 7, 28 => 0x76fe0e0e76e595be76dd16df76d0c1e376ce319076cc466276bbf7e376abcfae76a6eed276883f0f767a2845765f42f5764f73f7763e9c90761ade597600854875f001ec75eb64df75e8794b75cfd6e375c014537579e8487532208c75201c53750911b274ff7fa474fb6bb774e4177e74df0af474d49ade74ce106174cc570674ae003a749df1ce747d87ae74730a65745af8cf7440f117743377b57419a07b74197fa67413256c741250437401bc6473f750a373d1733373b7125c73b1119373951930738a87c7738232117372f68a73722950736b23c97369766e734c9f767349cac27348088d731d845a73122590730b3a7572a64171729b2e0772869f18
  | 7, 29 => 0x7bac4d1a7b8ebac67b79ec407b52ee217b43b31d7b3e74f07b3759e07b31925d7b09e3c77b0259c67af607237ad120b07ac3e1087ac28d1c7abd97ab7aa33c1d7a8c37777a7a8aa97a6fc7c07a608c397a5ac6337a5120837a5040567a451b037a32935a7a2be2bb7a2269da79f8070b79e6d0c779c53e6079bb57ff797a41607976ef16794886ac792a76d379227995790cff897901513c78fb876978d8d13c78b7da0b78b151a6789e7b0c789d0a56787c20127862d689785ddb12785978f078473d1b78461b8b783d8b9378204d05780c022477dfd53c77ca41f377b2125f77a60ff377a4951e7791cd22777fa359775c019477496a09773c500e773a9c7c
  | 7, 30 => 0x7fc8d0e97fb6fad07f8349fe7f7e231a7f7ae9a97f6c93bd7f69ef527f68cafb7f6227847f5b88137f4a638f7f45c3837f348d087f2c3b7f7f295a5c7f2619507f1dbf9e7f18940b7eee8de77ee843c37edd58257eb736227ea33a917ea058c27e9e811e7e9642097e24589d7e1d1e337e103b177dfdaacd7df44e697de5e2f37de22fbb7dc7732a7db63e707d9e80da7d93a6d17d6e9ad67d66c07c7d5659aa7d4a419d7d42df457d3d964e7d0176117cf9986b7cf70da37cbd2ffa7cb06ffd7ca027e27c9f7e7c7c907f077c85f1297c7fc2207c770aec7c6936f37c529ac97c3f68397c1ebfe47c14e1757c02c2c77beda6217bde17317bd8a2127bd5540b
  | 7, 31 => 0x840d5ca88401ad4183facee083b31a7d83b0974b8394a9d48369a8098363c3f68356cca2834f0777833c7e9483324e8f8315c732830dd61583079e2782ff2eb582e87a7982c16af282c03d7082b6236a82b0af5c829647d082910ce7828ac9e3827a48dc8236f38f820ee78981f4712381cce06b81c6378481b3a2aa81a6805f819c32b2819b4b0881975c2381957b358192eb998170c2f1815ee8dc81573a6981414c05813c58c98128f3f380de33ee80d3e75480c929bb80c6784c80c5a2ed80c5473880a5b7b080a4e2c78077f719806c43f78061f032805199b480500fae803a6ab48032d812803070bd80231ba08010e5eb801009e77ff196777fe5081c
  | 7, 32 => 0x888486d18869664f885bec33885bca2d8856635b8838fbc3883789f087fab65387ef3f0887d1b4c887ce90da87c93d7087bbf4f987bb51d987b0a97e87a82a1f877e11d18764b15b874f8de9874a584a87428a31873c288b8737715887263362870c485c86d62f9686bb989c86babab686b04920869993fc868b04e4868219cd865f7def86551e1886519f6a864345b3864129a3863d2078862496c98618717386148b2b860ee2cf860171a285f11fe385c3ded685bc077785b1d8b385a908c185a4cbd1856e0b6d85646c2b855114c484ffe6e484eb872d84e3490d84d2c17584b77d6d84b6a26a84b1beab8453f5e7843f18338428a1a9841e33b984135e95
  | 7, 33 => 0x8c138cbf8c03c8b18bfbe3e68be3e6828bd8ba188bd6858c8bd60d088bc6b8af8bc5ca3f8ba351498ba1dbf28b970fe28b90331e8b793b1c8b69ff958b6341d58b5d84818b5caf6a8b55b5f88b51c3df8b34a47b8b33bd8c8b2f2b7f8af1b6418addff2e8ac1d3288ab5e41b8aa470828a9de2f18a7a9db88a70cca28a6e0dba8a65435c8a58178c8a388c608a3184f08a2f7db28a1fe8d98a1656d289f3be1789dea0d689cf4ea789bf68078997b8878994cd6f898c341e89639459895897d48952d794894e9e1a893198eb89274b7789148cd388eea6bb88ddb23a88cdbab988cc643e88c3bb4f88b703e688b59c8a88a4e8f288a15f9d8899b4438898bcd5
  | 7, 34 => 0x90943691908d554b9083054490825d66907751c89064af8a9061903f90570904901bee028ffbf1128ff96af68feb9e328fdfe3ad8fd4ba888faa2cc78fa4fb548f8c10978f8b65ae8f53ddf38f533e868f2f8aec8f042eb78ef26ed98ee001eb8ed3aa658ec614628ec351418ebe8cb08ea6f3078e9e57b48e6a85208e6302838e4b49138e3d634f8e39c6d18e032ec18dfa8a278db72a9c8da850658da49ffe8da284ba8d8425078d7d71178d7869e68d516a528d42bbb98d3aeff68d037e4f8cfc787e8ced1e498cdfc6688cd297818ccad26d8cbb13f68ca0c83b8c9b55918c899ec68c7cbb378c76a0dc8c764e5c8c74d8708c491a168c488a708c445804
  | 7, 35 => 0x950538a994ffe11f94ee460f94dfc1a194a95f5e949a11839495692c9492ddb29487229194726a8694603ffe944134c7944001239437159c9422b074940baf2d93e29c4493d56e6b93ce8a9d93a98caf939c814393987dbb9353153f935241a4934ff48a934f2dc493492a3b93384e8a930bf36e930b8fee9305732e92f16e5692e53e3792e4a40692ddd80692dc81ee92c1fb7a92b178be92acb0459279fe0e9274a5289268e2c5924e3119923dff42923619c091fa42b691d7069f91d39d7891baad6591b813ea91b1285d91a36be2919eb1cf918b00929180cfe5917c3dee9163d969915e5498915a2b2491582cc49129830d911fadd9910a122a909d860b
  | 7, 36 => 0x98fa7c8098f75e4d98f5fe4c98f04ae198c6cc9598c30bb09889b7f1986e80b7983b3f259811ba83980f33cf980e822f97fafd0c97fa955c97e6f80697e3684197d1cea797c30c2d979d33709783268b9781008d977abe1e9773f442975799e5974a5a399737905a97356dab972d453d972b1cb8971f8fb696fce5c696e4c09796d1447a96d0132196ca0bd596c175dd96b479c996ae3f2d969c8921967edfc8967933609677bd2a96652bf4965c958996305e1096134b2695ff77d895feb81b95ce48c695c99a0d95c7433b95c31af895a00a35959bf29995965e4095715e5f956ad3289556175c9553881e95522fc3954d6df6954a07bc951f6917951eb3b8
  | 7, 37 => 0x9c6ed4af9c542e1a9c3461a49c31e4e49c3145639c2d39779c0945a09c029e899bea9eb89be75a369be65e189bce6d3a9bce09ba9ba8ca2e9ba744209ba462de9ba147599b9703f59b8e2a269b7ebf0d9b747a899b2dce579b2d96d29b2a611f9b27740c9b0132a19af8ecd19ae6ce239ae4fffe9ad9e68b9ad2e1509acc70499acbd0c09abae1599a9b4f5e9a8eb4af9a67f3379a5e5fd59a56ee569a4f8c709a4707359a31aaa69a1aac199a158b9b9a00616199f7dc2499ed80b299eb329f99e4045f99c9a77399c93a3e99b1d5d8999ca1e9999b87279976ff8e9972845b995097ba9944d26b993a66329937be1a99344bb29933d002992c9f8b990154d4
  | 7, 38 => 0xa070f222a06bbb55a06a0ba9a04acc1ea0430a9ba03fb90ca03eb38fa03a73baa0230024a00a9e069ffc2a4e9fe8dfc29fdf0d1f9fd92c0e9fc0eb1c9faf3e409f9f4eb09f8e25069f1dec7a9ee8d9bc9eb1c3c19e7968089e7937709e6a3a109e68ddc59e5912e49e500e169e4ff7719e3bb3879e31fd9a9e2dbe589e0d47ce9e05ebda9dfb40999df7d4cb9df108529deb9d439db7a1849db4d2679d8cd93b9d5c02279d4e037f9d3f5ef19d3f16bb9d3df8079d3bb55d9d2fe6949d1c0c8f9d14bd429d12b9ba9d00bb7c9cf729b79cee05e09cdc8e519cd5fbe69cb4282f9ca6e41b9ca6bdbc9ca61f269ca607d99c9eb18e9c7f2c819c6f3efa9c6f382f
  | 7, 39 => 0xa4b1ae6aa4a067c7a497a2f7a46ffd55a462bf88a4626ff5a45562f0a439d4f4a42ac53aa3f3bc78a3e70f89a3d38329a3c6d6c3a3bb3777a3b74bbea3a86329a39c9fa5a375a935a37451fca3731f65a362e6c5a3569a00a350c817a33be304a333f748a324a82ba317fe4ba2e072faa2dd25e5a2c09647a26fa34ca26bba75a24f97f8a24ca910a24202b9a241a4fda22d4b67a21cebf3a207c741a1ea4d8da1c22db6a1a6dac3a1a6cf88a19e83e6a19e45a6a19ac5dda18a9acca16e2d7aa14a8c27a142df4ca116a24ca1146739a0fe0114a0fb542da0f92c9ea0e18795a0d0a45ea0a63845a0a58af5a093d74aa08d4ee5a0855b69a0809e73a0787c23
  | 7, 40 => 0xa866c8e8a862bd1da84a90f6a84315e6a837e8f9a82ed5cca8255610a8239117a82101fba8206948a7ffa543a7de7870a7dcea2da7db6d6fa7b2d288a7b0650ba78974f5a7861711a785dcf1a76b4f4da765d7faa76199bca75add60a7376faea73712f8a7358eeda73369e3a721479da71daad5a719efdea7157c3ba7153f15a7070867a6eaaadba6bea662a6b0199ca6ae84b7a697cd48a68d0905a67adccfa66aaf8fa63f4fafa6375980a6365dcfa5f61e06a5f1ecc4a5ecf5e0a5d481aca5d0888ea5c7071fa5ba3af2a5ae4bb6a5a64e1fa59c3476a596fabaa5812089a5592595a54714f0a53c2689a51b3bbca50155e6a4d35194a4c25faea4b45bdf
  | 7, 41 => 0xace3ce9cacddb1dcacd716ecacbf819aacac968aaca5b365ac86f3eeac7e3138ac49eb08ac370a2eac2bc6f6ac203c81ac08012babf9e0bdabf7c5d0abe68b3cabe5a722abd18288abbbc2b9abad731daba7945fab812193ab7a8180ab6b67d5ab5fb83fab53ab32ab259538ab08b705aaf8b53caaf7e2b6aad24ca0aa9d1b2caa6baa8baa687f22aa61b361aa4b1f9faa3cee38aa3324b1a9f55f67a9edc82fa9e87709a9c34916a9b20029a9a87301a99fc019a9925c3da9851227a97ad6a0a97773a7a96554f9a95a97cfa9536d8da930a090a9208db7a9167feca91417a0a90d5b2ea8d17e70a8d0e661a8b2d01fa8a196eda89f4e6ea87832e0a86797ba
  | 7, 42 => 0xb15d9913b1514e89b1513812b11cca9ab1034c0fb0df3a84b0dcbed4b0c810ccb0b5f4abb09a7092b086c2b3b08687b5b03b1c5fb03a9b5bb02ea413b0242f0cb00e18b2b00c731faffbd78dafea3a03afdf64feafd5efccafcba01eafa9b033afa4eddaafa29f8baf99e6ccaf81c9c5af7c994caf6a54ceaf5a27acaf3327ccaf2bc6ccaf25680daf215a11af2022c0aee9412baedbeef0aed9c943aed822e5aec6d8ddaec114e0aeb8f7e5aeacd1bbaea16477ae7c8ff5ae7a07f8ae4f062dae448bcfae288fb8ae0bcf42adf473f8adcd7a96adb23f2dadaf69d8ada685f3ad9e7681ad864623ad74bff1ad508131ad444677ad09eef0acf651fbaceb1a5b
  | 7, 43 => 0xb5902909b574c2ceb57154edb55d8008b557fa84b54a1540b53b688ab5252f67b4d3a14db4bd3eacb4ab1ffeb4868a20b4826f84b47e588cb4659c05b45c9714b442c708b4265a72b4260588b4122ae2b3e969ddb3d1d119b3bfa749b3842a74b36b082ab369e4f5b3686ebfb3562109b34d471eb34b9406b332743ab32aaabeb320141eb30c2abeb2f9fb01b2f88354b2ec0973b2e664a6b2d9ac48b2bc2bc8b2a50143b2a00218b299699db28e24e8b28d777ab28a2fa9b2828ebdb275c1e6b274a0a9b26f73fdb26a3914b2069b61b1ea3e9eb1e9f931b1e7f795b1e370ccb1d2d40ab1b90588b1a60c98b18896bbb1838f47b177d426b16a478fb165918a
  | 7, 44 => 0xb9a1b450b99b2aaeb9858bbbb985498cb978175fb96663b4b96455b7b95bf854b94491b5b93df28eb93a9098b9238bb6b91232bfb9114bf3b90d0024b8db78a7b8d80bcbb8d3c4d2b8d0b8ccb8a23c8fb8997bc3b88ec8b7b875c2d6b85a0923b85802fcb85423bdb81d8059b80a3c48b802dc33b7fafb32b7bcc975b7bc432ab7bab91cb7aeeec9b793cbc6b784502bb763de43b758a4ccb749d50ab740e981b737b8cab731e415b72bfc32b72283dbb71f4a81b70b5daeb6e2d1dcb6e02c80b6b913f1b69745e2b6967739b647135db63e8ff7b63c41bbb6358400b61a2cefb5e1f2deb5e1844eb5e0fc76b5ca4c10b5ba85f3b5b77e2ab5b461f1b5a64868
  | 7, 45 => 0xbd55ac4fbd533e3fbd4cae9ebd411f91bd3a0726bd341972bd16353ebd15224cbcfe4169bcf80b4bbcf1bee7bcf03cf9bcd8af87bcabe3a9bca9ea1ebc8e2812bc885194bc55a6dcbc46e65ebc45abcfbc43f923bc2067d6bc1d1430bbf73495bbf2c6b6bbe6e79bbbdbb2cabbd7439fbbbb236ebbb4f983bbaadf54bba904c0bba3605bbb8e9d20bb6d93c2bb6714abbb60af6abb4e1c3ebb49c479bb35131dbb2eb722bb067030baf14e5fbae09287bad421dfbac6ac71bac1439dbabac4efba879279ba7d8ad0ba68d39dba601ca1ba47a138ba2fc850ba1aaad3ba040188b9fb3ed2b9f6f76eb9dd9279b9d468fcb9cc0f4ab9ca7d3ab9c6ad7bb9b16abc
  | 7, 46 => 0xc1522c87c1438dfbc124aa0ac11b76cfc110ea0ec10c93d2c10c1b3bc10adb92c1009540c0f38e65c0df4715c0c154b4c0a7fd53c091b6e1c08a7c9fc0828f42c053985ac04179acc0324461c02871dec024ab76c0178e5dc00f909ec0074296bfe1c44dbfd96551bfcdd77abfcca165bfc70d9dbfb0bb14bf811121bf7e8ccdbf653cc4bf52f044bf2fb475bf1f539ebf1361a9bf12365abf0ddd28bf09e5eabf098a62bed1f422beb770adbeb019d9bea8a574be9d731cbe8f5abbbe8ef73bbe4f5a30be4929dbbe196fedbe16890ebe1213a2be018efebdc416debdbed188bdbc3f11bdb9d175bdb59ca2bdae04d1bd692db8bd5d4066bd5c6ceabd569d44
  | 7, 47 => 0xc5af0796c59e1366c59bd0c0c58ed7dfc58dfe2bc5825014c57fd30dc57c39f0c5627f99c53b428bc532c1fdc522215ec5093225c4f17c22c4e571b1c4cf2a05c4c61561c4b85152c49c03f2c40a0846c406c3f6c405f0aac3f04a81c3e5b604c3db5c70c3c143e6c3ab3cffc3aa5cb7c38bd864c380b1afc36eb52dc3666d27c35cbd48c3552577c3248b03c317b5fbc3101f35c2f3dd45c2e887f9c2e53db0c2cdd7e9c2c7dd60c2c25392c2a67a92c264e8a7c25a9646c2427bd8c22b236ac2290d86c22874bcc1fd94bec1f40676c1ea7837c1e3f5d4c1ddd08bc1ce2836c1cbd369c1bf713cc1b1df49c18ac36bc180557dc1732924c15b6c67c158b17a
  | 7, 48 => 0xcac05273cabe2c2bcabc859bca996e56ca957507ca5b2325ca04774ec9f8ee7ac9e88a2ac9d3559fc9c45eccc9afe941c99664fac9875b42c947634fc93668ffc93615f1c90b667ac8fd7c87c8f8b2c0c8f6461cc8da031cc8bf4a13c8b2c17ac88e91adc88cbe2fc87c4895c861da35c85246a6c83c1dabc82744dbc825829cc81e2380c818f3ddc802f5cdc7d749a7c7b58e37c7a0b93ec77fb61dc7765f9dc76aca4fc740ca57c731f006c72a8082c722c4afc703088cc6fe3e7cc6d9a3e1c6b51e10c6af14d6c69e7be3c690441dc6845cb4c66c1ee5c65854a2c62a9dcdc629c73fc61fa59ec6073181c5f87b2fc5d82793c5d622bcc5c197f6c5bbbdec
  | 7, 49 => 0xcee96efccee27a34cedaf033ced54856cec4df56cea694c5ce9c234ace9bbdfbce851848ce82affcce6b0b63ce5aae32ce4ad0efce43ae61ce4016ccce3a7c7bce32f271ce07748ecdfe4436cdf98974cdefb0f9cdc6324ccdc18071cdb1cde9cd8e8064cd8a0110cd8357a1cd6d5593cd69bcd2cd52d7cdcd4223a3cd2585cccd18a10acce6e03ecce560caccddbfd0ccc52a17ccaf2f41cc8ae98ccc5e9a47cc5dd503cc5cc0d2cc5b0663cc51631ccc4d017bcc3c097fcc32a41fcc2bd7f7cc2a050dcc14f44dcbfe47a3cbd6d1cbcbcb9f73cbb2a048cb957383cb914436cb7d4e04cb5012d4cb498a6fcb373d6ecb0f3c3ccafec675cafc3a61cae7dc61
  | 7, 50 => 0xd31e59f0d30289fcd2f50777d2f274dfd2d79b92d2d4b27bd2c00a2fd2bf198dd2bb8cdfd2b1f273d2b04a79d281ea23d260218cd25fdb2ad257e8b9d21d77dcd1fc6b68d1e84d7ad1d95c54d1cce4d6d1c7e360d1bc3fabd1bac628d1ab2aa9d19e99b9d1967357d194a595d18f4277d18613e3d1644545d15e650dd145726ed1401ae4d130e37ad1258eaad11c0b79d10ff778d10c1a82d0eb8f21d0e39c5cd0e09d4cd0cd3286d0c16583d0b92cb0d0ac00cad06fa9abd0649f16d062548ed049b8c8d016bf98d008a737d00843b7cff609b7cff4f76dcff39503cfc0ca30cfb83305cfacdd5dcf73c5f6cf65523ecf1ee104cf104267cef74cf6cef66f10
  | 7, 51 => 0xd6e2b88bd6e1497fd6ca8d5ed6bcc221d6b7954cd6a04de8d69eb6ddd6951e9fd68d8f28d6827ea1d6825c7dd632e366d61a4d78d6135f59d613006ad5fc183ad5e6dcbdd5e404bfd5b41e40d5b2be20d59cac0ed59398d9d57f7a4cd5379812d533aff5d532a812d5220327d50ef428d4f171c4d4f0f799d4e60e6fd4d98ad4d4bfa9e1d4ae3f34d499a52ad455c97ed43e7fbdd43a869fd423a206d41890d1d4144138d40a27d4d40806fed4050714d3fcff7dd3e6f896d3e45aa5d3d3e2c2d3cbe778d3c51035d3a57e94d39eec29d38539cdd37f1829d379eceed36d52f2d35e178cd35d4250d35944dbd3571d07d3425127d33e04d2d338bdb8d31f0ceb
  | 7, 52 => 0xd9fcea24d9f15fedd9e1c09ed9e0ee8ed9d3059ed9c9159dd9c6cb2fd9c3afa4d9a61628d9a4f755d98f9349d984ba31d97bef22d96b5e00d95c3b61d95402cdd952f37fd91eb794d8f49365d8efac19d8ed43cdd8e17f45d8e04d46d8d69c0bd8c624d8d8c3bfbfd8bf6646d8b7b395d8ab9a40d89dfb22d8961c4ad85d2fefd857c640d853c8cdd852b343d8513566d82ac424d80f767ed80abeddd808765ed7f9dca0d7f5b952d7ed1838d7e768cfd7e1811ed7e15ad0d7c3a15ed7b10725d7af0b28d7ad4458d7a0e62ad799948dd78cb907d7899138d7660953d73f0427d734ab98d72fb4fad71e836ad71d245bd71bb645d719f753d71460e3d70b94fe
  | 7, 53 => 0xdd95429add8ac5ecdd6356c7dd4c907edd3dc04edd31dd94dd29ad5edd27bf43dd22f5f6dd1a0a21dd1246badd076004dcf66048dccf3521dcc2d6ebdc8da6cedc798a46dc6bdf6adc62a1d1dc52b190dc15be7adc018a2adc0124e1dbff3966dbef7805dbc5c0d9dbba7fffdbaaaeb5dba90328dba4c9b0db9809f9db94eee6db43c94ddb33ab15db27b5cbdb24685edaf3b57ddaee08b8dae8fe94dae3d806dae3a970dad14fd0dabcacbbdab97135dab95c9ddaa4971fdaa45531da9b71c7da8cc9a8da895319da877bbada803c01da7c2b47da778c38da6a175ada61dd2cda5e734eda4d8193da457359da2fc246da2eb777da24cbc4da211020da02eaed
  | 7, 54 => 0xe2295a12e2199ef9e1f74cd8e1edd638e1e4d452e1d7347fe1d56546e15e6948e1560784e1410c7ae116a627e0f74a87e0ed9f5be0e4ad7be0bfa32fe0b0c46fe0addcd6e06f8279e057fc0ce01f1c9be01d51f1e00cf004dffef7bddff5649cdfeff946dfefc40fdfe89ceedfdf702fdfce52b2dfb96348dfacfbf5df99d6a4df96d3c5df8e6ae0df8c7657df6f1cf8df6ad04adf4f26fbdf4de9fedf21d78fdf138139df0bc77bdf03b29cdeeb28eddea768b3de914563de53bb01de4dbcd2de49630fde41b497de3f5106de3480bcde2d6931de1ab4d7de1706d8ddf1e884ddec463cdde71488dde246f4ddde2f58dddd946cddcad491ddc67908ddb39b1e
  | 7, 55 => 0xe5ae6e8ce5ac919ce5996144e58377c9e563d517e542f83be5419b8be529538ce525853ae504fe09e4c8cbf0e4c12274e4b92357e4a90531e4a63fcce4966ad9e47822bee46f7636e46f4b18e45d47dfe44ff14fe437c9cfe42f31a7e41eb235e41b85bfe40d1f0ae40bfd58e405ac2be39a5cc5e3990d74e38f2d78e37f5dabe3764d97e36ea3a8e35d3fd8e342e634e32e2bb4e32ad76de3247725e320b0f0e3106e12e30df211e30b4624e2fab28ee2f9a903e2f59de5e2eeba90e2d452cfe2d0f16ee2cae4a0e2bb1694e2ba2073e29d40dce29557f5e28ec4fbe27f8974e277a43ce27552aee260d469e25821fce24bb148e244b55ee23a18e3e22d2fa5
  | 7, 56 => 0xe98bb91ae9851c0be9840b59e9799f20e9615f3ae95e0499e959aea6e93d90ece939b56ee9368bc0e935373ae92b5420e927bc4fe915f6bce9060583e8e5ed2ae8e13f4fe8cf8ba4e8cea76ae8cb42f1e8bab8e2e8b32ee1e8a202a5e881f5cbe8756fc2e851780de843adcfe82b1c81e818f2fae818e661e8009180e7f44a52e7eb30e7e7deeac6e7d853b3e7d106dae7c15b58e7c060b3e7bd6f55e7b16265e748f0cae74840b9e731742de7311744e72c0a9ce72b167be6ed781be6dd54f1e6c9bcbee6c40734e67f8be1e6692a2fe65be278e655e40be651e520e645392be6334511e626c786e60d5684e606c9f9e5f37bbee5f2c308e5e191b6e5b41e25
  | 7, 57 => 0xed115675ed105b43ed07d4aded07712ded069347ed0525e3ecf958ccecf6989eecf62e70ecf0a9bdeceb1d3bece56c8decb91f5fec7cce0aec71a0e8ec706f5aec6ceab8ec6468d1ec41d777ec31def3ec15bfe8ec1226f1ec000843ebeee4e2ebe5279febe30bfdebaed3bfeba52384eb9e1ad9eb9e1840eb9304d6eb7f205deb7e1f2aeb75c9ddeb650627eb605c85eb5bbcf8eb58a678eb584f55eb4a5e13eb406b8feb38aa07eb2f219eeb2014dbeb076764eaf82623ead8cca8ead36173eac36ef1eaa78c21ea97df12ea843f78ea60b1e1ea4d85d2ea487011ea483678ea34adbdea2a6b8de9e17778e9e08265e9d791d3e9c148f5e9b170b7e99fd577
  | 7, 58 => 0xf16ad3a3f14e522ff147f2cff13014b7f101fc6ef100029ef0f73096f0e4d49bf0e3d3acf0d13919f0c6c3e5f0c49457f0b66f51f0a4ef4bf08f4c22f08300cdf071128bf065cdd6f05e0487f0546a64f04df3e5f047ce9cf041e202f0296f4df024216fefaeb364ef95be8def57b8faef3a7f4cef35bc87ef335fc1ef30bf30ef2c4c96ef19bf5fef17654aeef25d11eef0c183eeea3911eee8ad45eee2b68feedfda63eedc5c93eec28e3deeb5fbabeeaef107ee9d1699ee4826fbee4053a3ee37f083ee21ebdbee1834a1ee16be6bee12c54dee0296c1edfb96caedf00c4ceddbee4dedc35d48eda5e1e9ed8629efed5d787bed2d3eceed27dc13ed26731f
  | 7, 59 => 0xf5e05daef5c74da0f5b4f1e4f58eacb7f56533d5f5373f08f52bda7cf51b75b9f517e2e5f4f2ec5df4d2a7daf4c930adf4b893baf4b303e2f4aedb14f4a423e9f48492a0f47b8f92f47712f4f43f0545f4399e49f42435d0f41c0488f4168d58f4081177f3faf2e1f3f82decf3f428f6f3f362c3f3ee0630f3caa704f3a1f4fef3898ba0f3733036f37209e4f367d1f7f347cb6ff330be07f325ddd4f3206645f2f28de3f2df8832f2d7cacef2d6ebbff2d2bd4ef2c6f385f2afb1f4f2a525acf280ddebf257469bf23004eef22de2fdf21bf636f21b1b9ef21939acf206f478f205c88bf1dc0baff1d95b6df1ce1097f1b3eecdf1b3849bf1784439f170600a
  | 7, 60 => 0xfab0dfb1faa4bae6faa3a2ccfa9321d7fa76e4f5fa6aefcffa683c32fa56b6befa4e962dfa48d886fa34bf9efa25ad8bfa1398e4fa12ce2afa0187f4f9f779d9f9c44b15f9b38880f989d721f964d1c6f95b9794f95590f2f9552142f93d46e7f93c1476f93275d2f92dd199f9208f7cf9042433f8ea08e3f8c23d46f8b4bb56f8872023f880c6d4f87c439df874971ff84aa17ff833943df821a1bdf81aa65df8177d64f7c46fa3f79cbb55f7940a2df7813a1af76b866af72ec109f7273050f720e0b3f6fb34a4f6f4507cf6e2d052f6da13f8f6d72280f6a9cb55f68e4a3df682b90af66bbbf2f660409df642186cf635a2a4f60b2de0f5f16f3af5ed84a4
  | 7, 61 => 0xfee14d72feb44056fe971ab2fe89ac1cfe7e7e7afe69f639fe68ae81fe5d9314fe55b94cfe554becfe2f40d2fe02b8adfdeaed64fdb57673fdaefc54fda5e45cfd9d02e8fd90ee05fd8afa16fd87d69ffd676c26fd61e73afd5bb094fd536d0dfd2ce99afd1bebb2fd1304b1fcfad091fcef1659fcecae0dfcd4a1affccaddc6fcc3aa8ffcbffa39fcaa14ddfca86e1afc68aba3fc6764f0fc3bbf7bfc199f16fc0462fafc02cecffbfc5270fbf0f4d9fbc9c67bfbc7ad2efbc1bc8dfbb6296bfba57992fba0428cfb92bdb9fb564cfffb3e6e67fb2e4632fb1cf21bfb0a0772fb01e806faf397f8faefc958fae88890fad2fb22facfb439fab6ff8cfab6d8dd
  | 7, 62 => 0xffff0634fffea3a6ffd17f63ffc58e99ffc557bdffc2b43affb86463ffb3f673ff86fb6aff86098aff7d79b1ff74b5d2ff658259ff60075cff58e3f3ff5058faff17c595ff083ac1fef815ebfef2921bfee6b457
  | 8, 0 => 0x1439cce413ec0a33133606d9131d3b5412fd05a512d88d1712b5374512a036a6128177ed126f593f11f546a611b6e00f11afac1a116093e11106cdc710bcd6ce10af5719109989db108a8de81026e8da0f970d4b0f1c517e0ecd7e060eccb7400e9187990e62c7b30db3a33c0d4c5b2b0d359d660d31a8270cda57470cd29d6b0cc838990c5bdf350c11c00d0b15b6280ae213d90a9f6c030a5133e109efeca509c8d28f08cb2a3507f0d02407a3890607852a5a07695452075d3abb07540f0806d33f7406940e550621f9fe05a02dba04be9b5d0402104d03e5727603490f6b0346c6ec02cb099502c7e1c6020fff7e01c0cf2f01baa9f4007bfa2a002f4827
  | 8, 1 => 0x2a5066c529e93d172990644b293de18528f2496d28a5bcb428615818285b3b58276f815f26f479f92639e61125ba77b4250036df23d4986c23937e852358f6eb220a9a9b2205790021d460ea21a9023c212bd5322085ba6f1feb40ca1feab86f1f96edc61f505e561eb180c41dbf2e791da0f8bb1d2459041d22f2e51c91f0b51c1160c61c02e4e51ad3e37a1a52295d1a4426601a3039c419edd2a919959b0d196926bf194eea6e1917953718ed5c0818bc18ae18b98c20189246be186b8f5c18097fbf1803566017c02815178028051742223f174164871703b38d16fc488916c885cc167ebc1d14f312d414c25be714b7efae147be17a147387c814445611
  | 8, 2 => 0x3efe3b2b3e0800243da3a9703da141243d9f9c853d9cd9ed3d7b1e3a3d41059b3d0bb5b13d084ce73cc117773c79d3023c5cd0913c05e1c63b9517d93b8c25f93b6b92a33afc16493a9cdd1a3a97ffb839ab2b1a398f9d1e392a12193889bf72386dc6753860df7e382614fb380b1a5e37fc88ca37c1829f37a8b67b35e8537e35db2393359581363578c84e3551f278352ef43834e3ed3034bca48e33c0c9003387c5c43265f799325683a631c49cd931b30d7c315f0dca313507a63123d1e430a6803d307f0a653069bd2d303ac8283028a97a2fda20902f1583e82ee5f83b2dbb214e2d6782ad2d505d862c33b3742b7a0cc62b5379482b384c952aa95048
  | 8, 3 => 0x5325690852bef5e252b2351451bfab7251a2f1b5516466395123e01950ba5f8b50a840dd509f8ca35046c4424fed6a864fd352fa4f85907a4f1c75a54f01e97c4ef5be6c4ed13bb34e2dd3f54def43ed4dcff4e94d2e4be94cae6cf64c8d80f44c6125d84be20cd84b8b4c2a4b43cfa04b36c4a04b0d46544a93910d4a258bc54a0c99e049d837ae49c137dd497bcdb24937a4af490e14d748bfad1f48be36e948a30f484749554c470ecdb246d9577146cd9c50465f78f8452bb7f644ea48904488eff643cfd02243cb072843a4ce5743a4cbbe436b49e542ed440f42a809fe41a234a6417604ab414c634940f62fdf409e34a43f643da43f521ef63f191140
  | 8, 4 => 0x67af13ba67360e8c6722ad006716b47367108e526601c8f4655e0be1655be55d6502a58764bb1a68644d15206438425e6430b85d63ff7f476371691462a89ff761b0ce8d619f6a4560c081b7604bbc7e60364b426013f4555fecffb25eec2d245ebd6c475e6214035e4e7aea5db7a25f5c5597f65c0fa18f5bf8a09c5b919bb95b8a9b545b5cf9ab5b1760205a9a33625a910ab55a24f22f595fd070595bb8d459428c4e5931249a58652e3d56cff38d56b1349156a65876567ab1f456713ef9563a3637562852a05619d07f55fdc57d55b00d5b55a96084559741d6557a73a0555e780a55239fa45514da2a53e4bf6553e3298153d94335533d435d532b31af
  | 8, 5 => 0x7b7c8fb07b4367897ac297f57a98c0657a51c3047a076bf279fc07f67985c0977937382478e4f5a277e48d2577d5519e779b444e76b73a4776abcfae7673e45e764d3db5764401fc75b7bbb07596bf2d75910ad37584e27374e1c74f742c1b0373be14ec739f2b39735a86ea72f58c2c7278be2071801e4470e422b070227bd6700149d46fef2b266f9675c96f653f376f36b6b86ee55b736ea16f056e3ca8b56dad8e6a6d42739e6d16df326ce0bd3b6c615d286bf5ec266bf2d3266be3cd786be357526bbf6b7e6b58cb236b3d020a6ad542766a866f276a314b076a20792e6a0e5a8069999003699447e769904ec9690b818468db01f76874221a685bd80f
  | 8, 6 => 0x8f9730f68f66a91b8f0950aa8ea1b5b78e5c135a8e3118c78d4f66ca8d29a2818cb80d3c8ca877188c5ba5cf8b3625d88b1d15ca8ae474e18a713de38969c355895dd9a18911bc2488f2ca4188c8f86087abe57287a84624877f470c86bb2776867440dc8646d6de861a5c8185b3ccb185a3bc0f859d96c685823cea857f377784d0ab2d84135e9584013fe783974926836a9b7e825d3957824f20f6824ebd7681a2fbbd816c4ed88129707a8128f3f38124f5e78112770580d4e88780cb920780b18522804dee4d80067e947fbb0c1d7f82a65d7f2d59fd7ed5e67c7e67abc27e2a903d7dd7bdf57dc3c7c37d57e2b57c40e7c27c1b05047c19cf5e7bdc910e
  | 8, 7 => 0xa05927dda022680c9f9b20929f57d0349ee8568d9eadcef39df24a1a9deb9d439de491ff9dd97e959dc6e8679d3b975e9cf9c3bc9cee05e09c6b500d9c4dfd449c26fc249c08a19f9bed4a379bea8a5f9bca85189b6ed1639b4c7f429b2c66e99b237b579b0132a19a80d3c49a02cdee99f9d8c3999e3acc99661cd898a25c379839f57d97b3be83979476b897181da9967edfc896292136960bbbd995cb9afe95b97c5095a70165958aec45956af0e495546bd09542aab194dbd1b49452b81d94213f909406f9df93b35b3e93080b4c92e1305c92a93537928a05769244de8392427637923c767591ffdd07917f8e979150519690943691903af60b900cc7b6
  | 8, 8 => 0xb7f96484b7ba7b55b7acf0edb6b375dab5f481dbb5bdd37bb41a71fab40c0b47b3ef6d88b35ff266b2fa4587b275c1e6b0b06ff8b0316723aff87daeafe37ca7af359018af1d0a4eaf0a244eaeeee7d9ae6ff2a8ae5dd3faae08364cadf473f8ad70b361ad1f9a1cad1974e1acd99b96acab5189ab8e1314ab858806ab75d046ab7128a0ab08b705aa70fe3daa1ba8b3a906a98fa8fdcabba8f48ae1a888922ba837e8f9a7de7870a7787976a7420870a70cc526a6ea9da8a6cb0c5fa65d0717a64e8b36a61c3eeda5c5513da54e664ba4c9dd97a4c92733a451de4ea3d3d878a3bebdf8a26835d3a1ea2ffda184c90da156df12a12b7e51a0bdc985a0643912
  | 8, 9 => 0xcccd458fcc39a4bbcb884e68cb78c448cb41d630cad7f953ca965058ca93785dca5896e9ca3cd449ca1e5d15c9ad816cc98e47ffc982fc62c9123a57c90dcec6c8bac5fac88323f1c7fd48dcc7b80108c74aa3c2c724aea6c70c5a48c638f60bc629c73fc613a061c58557c3c5547d17c5164b1ec3827a75c3254894c2157f87c1ad5ec7c169a7a0c1645d2cc11b76cfc0edcc81c09467eac088584ac026c9e4c02126d4c016ba9bbfa320febf75efa6bf42ed9bbec1ae41beaf8f93be769f18be2c3e52bd541193bd15572dbcfd0d22bbd7439fba7a062eba53eca2ba427f45ba322c81ba2b822db9fc0058b9c192a0b981579cb8db3bf4b806c79fb800f691
  | 8, 10 => 0xe337d007e2a22ed1e286305de27df1c3e2760958e1f09bdde0fcdae2e0e498f6e0b0bd65e0637ff5e042b81ddf1b03fdde2570bcddce86eeddb2f137dc5b1b28dc06615adbe0235adb7c6105db747efcdb0d61cedae80bf1dae1e332da5e734eda067d68da025fd3d99ad6ebd992242bd8c496b1d80e38fad7fdd228d753c3f4d749a837d7000549d69e5019d5be2d13d58f793dd5053b33d4b4a79ed48d31c6d428db12d4034cd6d3f12e28d3ba0645d35f5289d2c7c583d2b37aa2d271ba71d23eabb7d175aa0ed11942a1d118e234d0c3bd27d0bc3a17d0ab1f49d09be3c2d0774f61cf7791e2cf352890cedaf033ceb7c1d8ce63f497ce16f6e3cddc3d11
  | 8, 11 => 0xf42e45c1f3f2f90df3c7c4c5f3898ba0f36e4cfcf303e5cdf26d989ff24622c7f1de1c4af1dccc71f198da04f168ee5bf0715766f04782b3f029aa86ef2e9b0feee8ad45eecba126eeca28f2eeb98278ee9b0dd6ee18b783edacebaced98e6d4ed6973f8ed070007ed03ec8bece124ddeccf062fecc677f9ec85e6b5ec663512ec58a0dbec4ae460ec23b66cec01c0ebebffa542ebe13684eb5881baeb406b8feb1c83beeacf38b1ea5d0618ea36d74ae9f6ba3be9e3dfc4e9877a69e95ac8b5e8a9e5dbe6c3db03e6a45857e6918e0be6527f1ce604fcffe5f93c5de5685c65e5563db7e4ee680be4e004dee44ff14fe4386609e3cc9162e3aa85bde3a3bb46
  | 8, 12 => 0xfffdfc59ff652815ff257e59ff123350fee73185fee14d72fe5a0e72fe3ef46efddc089cfdb187fafd1304b1fce97b37fcd4c3e5fc4e4806fbadfa39fba0a51cfb8cf931fabb6945fab21684faa3a2ccf98cef47f8ec2452f8037aa5f7fa7a3ef7e5a0b6f75ba0adf6b22f67f6b00b97f6a010b9f63e7977f5f81425f5b49804f542c7dcf4ed8e48f4da989ff4c886ecf4b6683e
  | 9, 0 => 0xf9554771f61649e1eab44034c708d5a6c68acfd0c43bc065c0a94172b40748eeb158ad0fa42346309437159c8ff96af68302b3d677cbd18269904ec95c6222724e31041e448b58423ba45360196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x28a6a2106040036108028c0800000140710080000324c8201000826400c60000504c8410c00000000064082000c800812300000008400a4020032104210c00000000000002000003200620100000640144020036095100c00000002464100800002400e201000006401c40200404c8400c00008a990031800004132040300000000021820600414c8410c00000000000000800d842006302000006810a4020000041320804006c12a821800004132002300001b08a102604000000000000c0064004031800000000000006
  | 1 => 0x1908a082600003000a048c08006c02842981000c851109300002304099060000000c82008040064208011807650405905402001a820a106040036148404c08000019004100800c001812302001908200c60000000c800880400209a884181000c815012300001808401460400514c0420c08008c00a60181000003440a201000000301c40200000d00248040064082091800000034081201eca100b2128040000000000014006c1282098100000420c12010022a640826000032016410c00000020a64100800000180a201
  | 2 => 0x1b042882604000010d410800008402c84981000000000000200000010244000065109048c0800002080110000000000c810100000000102020000095100800000012020900800c810504300000000101c4020035109420c08000001401100800c851081300000006800a4020000085210804008c10a641800000001802201001800a10a6040032006048c0000602900298100000404c8201ec9080b10a80400000c5310804000010064100800d842002302ec2120b2108040035085420c08006c210091810000035081205
  | 3 => 0x10a030246040000104320804006a8820518100000054062000021a0100c604000000e04880800001aa031000000a25012302000006808240200464c1048c08006c10a05181001182140230200000208244000000806048c0800c422a051810000000812202000008a80c40000614c9018c080000208071000000032006200000000500440400000164108000000000030808018542002302003004281460400620d5104c0800000822010000000321042000030a8a10a6040036416214c08006aa1042181000c90180a302
  | 4 => 0x2306480c604000010d0188000020a1a09181000d921484302000008401c40400000410388040000290029010018021412302000006081c40200000c8008800008a98a0518100000255042000000007024400000008542080800a2a8884181000c545081302000040b2106040000016304808000c82c42981001154340a30200000a2a104040000000024404006280403181000d54200a302000aa2a01460400000c9210808000000005080800000080e200000000301c40000001143148000000000090828019502812302
  | 5 => 0xa00c40000000002044140000000428808000032012200000006aa084000042140214c0800000004208080000505042000020a8a10a6040065081048c08008401407181000004504120000000640144000062505410c08000020803100001182140e3020000c0702460400000c0018808004290809181000c510412302002304a88260400000140488000000000030828009910508302003006a90a60400000020188000007128091810011932412302000342082460400000c1018800000002a8410100000404c8200
  | 6 => 0x2a0244000005508018c08008c292629810010942002302001aa030146040001816420c08000000082082800991040e3020028a8a19260400000c82108000000288849000000010484201002306a8826040046085018c080060a2842981001183240a302001820302460400000d4104800000018009101000004150420000000a41824000065085048c080042a10209810000001812200000348401c604000010800880800001a8841010000051081205001aa030246040000006028800000d28a84181000000000e101
  | 7 => 0x21a01014604000180a048c0800001908010000000050852020010a42004604000080a048c0800000000000000000410c420000312628146040065085038c08008c10a42181000851040e3020030a868826040000109420808000d2284298100000000c0101000000101c40400000000104040020a1007181000d821412302001b04a88260400000000144040062a8a84181001802140e302002320b2126040032514214c08006480c091810000a03812302000002080c400000009403880000002028210000000000c5101
  | 8 => 0x4202440400104c9420c080042a90829810000000002101000b00b2106040021016214c08000021284100000005210d200002320b10a60400000c5008800008a88205181000003041220000210a418260400000d5008808006c82c2098100194324123020023242a106040046416324c08000000c01101000000000e105000008081c4000015494048c08006c92a20981000c50080a30200000820804000062141314c08006282c8418100000510c1200000000008020a0060145324c080042814091810018021406302
  | 9 => 0x3106a824604003040a048c08000019042900800d925012302001b28400c6040051416420c08006a8140918100000059082020012a842086040036484028c08008c90a071810000043402200001b042804604000004141080000a290a84181000980590830200000849904000065508410c080000080071000000004406201002286a10a6040010515324c08006c88205181000000281220000230648046040042094048c080000228429000008450085302000828a81460400460d5214c08008402c209810001a450c9302
  | 10 => 0x826a10a6040031402048c08006c928031810018550508302001322081460400000c04208080086804091810000045006202000006099040200464d5028c08006a2804298100000510812000022a03014604000000201880400c010a84181000d9214123020010a869086040061509420c08000010a42100001854200e302000aa2a024604003240a048c08000020a64100001854240630200000208144020061508410c08000d21005181000d50080a3020021262a106040025494048c08008c10a051810000040500200
  | 11 => 0x1b2420246040000101018800000c80c051810010905908302001b22a0246040063115214c0800caa10051810018045485302001b2208246040000000200404000019020900000002100220100000640804000000094104800000000062080800d5450813020010a8400460400514c9420c08004288205181000414200a30200000840824020051509420c08002c928091810001905841302000820b21060400000c0020808008c90a42181000002540e200000006000440400000121048040020928091810014530508302
  | 12 => 0x12a4a0826040015406048c0800000800310000000354402000008284a106040041514104c08008400c051810014545081302000000018820a0010514324c0800000000508280000214c8201002320b1026040036504028c08006c814091810011535085302001aa608146040021402038c08008c98a01181000005110d200000008010a4020001894048c08006ca10051810019421402302000000000420a0042002038c0800208140718100000250412020030a8a102604000010801880800c428286981000d91540a302
  | 13 => 0x2489040200464c9008c08004288209181001854200a302001b240a106040000100018800006c10a841810008525041302000008402440400614c9104c08000000060880800c942002302001aa840826040006841028c08008a90a05181000413240a3020010a8a1026040061548414c080082a0801181000d5500853020022a01014604000000a01880400001a8031000008500806302001322082460400000d0018804002081c0918100000410842000022a8a0826040042002018c08006c82c64981001894140a302
  | 14 => 0x30a6080c60400000c8200800006a88242181000003000a2020020a60a086040000114018800008a28042981000d5250123020022a608146040046081018c0800caa1003181000001040e20000000840144040025508104c0800001a809100000003040620100000010144020061508048c08000aa1a03181001054100e30200000609804000000101048800000c80c09181001190280e302000004280c4020046081038c08008c282629810018d4540a302000008a1824000000806038c08008c8a80518100188454c1302
  | 15 => 0x21a0b08260400000d5028800000d12820981000850080a3020021a8a81460400104c9048c08004282c8418100000420c820000000001922020042002028c0800209aa05181000000590d202000aa050246040062545420c0800000004888280000104022000020a64a086040031508018c080000102401000000043412200000044a02460400454c9028c080020a28429810011921412302001b24080c6040032514204c08006c10a031810010d4200630200000200244000021545420c0800c2a9080981000c900806302
  | 16 => 0x826aa106040035514214c08006482c84181001054100a30200000488824020043494048c0800a018a42981001153540a3020023040814604000080e048c08000000405100001404348530200000608144020042485420c0800c428a60981001812148430200004030146040050514324c08006082c84181000d91500a302001b0a090a6040000085028804008c28a64981000003400a201002306a902604000080a038c0800c29020318100041028123020000060a084000006914204c08006282c20981000d821484302
  | 17 => 0x21a0301460400214c1210c08006c90801181000d94500a302000004281c40200424c9420c08006c82c829810000040049201002306490a6040042508018c080042908071810010930508302001b2a2a106040036541420c0800a09a842981000000004010100000608044000061509104c080000000240808008500812302002128401c6040031508028c08006a88282181001155008530200312608146040045514028c08006c90a011810010d4200a302002080b20a6040021508210c08006292809181000c90080a302
  | 18 => 0x1826a8146040000085104804006ca1001181000c5450853020018a030246040021508038c08008c98a841810000010406201000008a00a4040043406048c08006c82c84981000d50584130200000641084020000005010808000010a64100000003250820200230a090a6040046495104c08000029062900000004350c20000000208144000036481048c0800000828410100000014c0202001b20a8146040032402048c0800c6a0a821810008532484302002306a8146040026454028c08000020a01100000c50180a302
  | 19 => 0x2326080c6040000000008400000018a8210000000404022000002a6480c6040046149304c0800002908090100000058c52020010a0301c604006150d018c08000002c64901001080180e3020018a840826040021416104c08008c9928418100041435083020010a8a81460400000c81048040000000030800000000041100001b20b1026040060149314c08008c28a60981000c93540a3020012a0b0826040006406038c08008c90a0118100085420063020022a8a10a60400464c1420c08006ca0801181000d945006302
  | 20 => 0x23260814604000008500880400609280918100000450812000010a0501c60400464c5028c080000208051000000031040205000008018040400514c5420c08000018a62100000002100a201001920b0826040021508028c08000002c429010000030004202001928a8146040063509420c08004292809181000d945041302002326480c6040000040104800000022840901001084500a3020018a050246040032508018c0800868140918100000204c8200000342081c6040046141324c08000000c09101000c142006302
  | 21 => 0x8a1924040000104008808000000020080000000000e100000006480c4040000094048808000000405101000d91050830200000a0a10404002140e048c0800a0a28429810011931412302001820301460400464d5104c08006c92820981000002100e2010018a84004604000180a038c080062882051810010d420023020031286814604001050d028c0800001a024900800d9215083020019284014604000000a038800006492809181000850180a3020022a8a192604000000a0488080060a10051810014032485302
  | 22 => 0x428044040000085210808000018a031010000031508202000008a0824040000115028808000010a051010000025441202000004082440400000c50088080000228429010000000084102000008a88240400000d5048808000008209101000001541220200000208144040000148304808000018a0910000000535092020000000100200000001501880800000008688000000355082020000062882402000004101880800000000908000000001041000000082a08404000000040440000001aa209010000000108102
  | 23 => 0x82a1040400000003244000000000840800000035085202000000019020000001082108080000004031010000000081101000008a98a4040000015028808000000002881000002500620200000420044040000006038808000028a649010000000041101000008290a40400000c5204808000018a051010000005841202000000020a20000000850488080000192051010000043402202000004281c40400000162048080000288841010000031485202000008081c404000010d204808000021a051010000005412202
  | 24 => 0x2081c40400000c1210808000021a8410100000000c4100000006a814404000011521480800000aa051010000032402202000000018a20000000d5214808000021209101000002040a202000008281c4040000101028808000020809101000002100e2020000020a124040000108104808000000042880000003040a202000006aa0840400000d5210808000000c0510100000404c9202000008a0044000000000400400000012a0910100000000c1100000004280c404000000a03880800001aa409010000040406202
  | 25 => 0x4201440400000c142080800000828210100000414c1202000006288240400000164048080000208091000000043441202000008a99240400000c5008804000020209101000004500a202000008680c4040000011028804000019201100800000000e102000000b2124040000085104808000000005080000004050820200000a010a40400001412108080000212031010000031412202000008280440400000c904880800000002488080000434122020000086a0240400001153048080000182091010000041406202
  | 26 => 0x82200400000001504880000001028410100000414122020000000218200000001641480800000a809101000000000a10200000a29024040000114314808000029a8090100000524c5202000008201c4040000109008808000008264901000004240e2020000084814404000001103880400000828690100000000c010200000a0a084040000141314808000022a409010000042104202000002a0144040000115210808000029286901000004140e200000008281440400000c101880800000004088000000414c9202
  | 27 => 0x10820000000c9410808000020a091000000030504202000000000c204000010510480800000824210100000504c920200000a2182404000010d21480800002908290100000450c120200000649024040000104028808000029a8290100000000c010000000002122000000000008408000010203101000005150920200000002002040000148434808000020007100000002040e202000008280c4000000109314808000021a84901000000001210200000a418a40400000954108080000000020810000021481202
  | 28 => 0xa49824040000105314808000021a82901000003048520200000a0a1a4040000140410800000028a86901000002040a2010000062814402000010932480800001920510080000154122000000084982404000010d2108080000282429010000024006201000008098a40400001092148080000102031008000031406201000000001020400000c9018804000028864901000002440e2010000080024400000014530480800001026410080000314c8201000006488240400000d50488000000192429010000015002200
  | 29 => 0x1041020000000212204000000031440800000004088100000000c1102000000020a20400000003244080000000808810000000085102000000021a204000000010440800002024290100000104c9201000002881c40200000c50188000000102071008000034441201000006281c40200000c903880400000a2051008000052505202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x141705c1600015020140500904c12044100000f038050340c02c0a0240801c060140400c0200400
  | 5, 1 => 0xa42802827098090002504c05018240000008c1908821048000801f0781d070120681b0680006418
  | 5, 2 => 0x640b0680b0b01903c1900017064140bc19064120b8090342d000050402c0140c000070ac0004c2a
  | 5, 3 => 0xa839044190d438024090dc05018190d821064240240b0d43407c050cc000c8190643102c0b0c01d
  | 5, 4 => 0x11c190a0191182c114190cc4410c25108300fc40104400fc21070250643e0f43c050130343b0143a
  | 5, 5 => 0x2c05064000443c080000c84a0c8050544008419064010240b064490644801435000440c83e01419
  | 5, 6 => 0x40140000000604442078000002602c140b04f1382b07c210004d0703f00018130480e84b02419
  | 5, 7 => 0x6400064320640004c0d0240b000091480004c1c05000128101440502c000541911c050e03906427
  | 5, 8 => 0x11c190b04f088140903504c5510c5400053134190840505819064190001a
  | 6, 0 => 0x1a06b0006a1a4151a0671986519063188611805f0005e0085d0545c0540b0005b168591605715813
  | 6, 1 => 0x1a47f1f87d0007c1ec7a1e42c1707801c000c8771d85c1d4740b04e160731c8711c06f1b8021b46c
  | 6, 2 => 0x2408f0248515c6f23c1d0248e054582348c0248122c8a2248821c00218852101520c82204141cc80
  | 6, 3 => 0x1f4a22841c2809f0549e2742c13c9c26c9a000150009926084024972589525093120021648324891
  | 6, 4 => 0x2c45b02415014b0024af2b8ad2b0ab220152a85c17000054581cca92a0a7298a508485044a428c59
  | 6, 5 => 0x2f8bd05402000a92f0b4080021a4bb024ba2e458054b8054a6000b72d8562d415160b4024b32c859
  | 6, 6 => 0x33cce33415024cc32cca054c932026090002a40931cc6100c531040258c330821304c0000bf1a409
  | 6, 7 => 0x50692049436cda250d905419090d8100d70005605484024d6354d434cd214c15344d00081d3305c
  | 6, 8 => 0x3ac1c36400300143a8e91c0983a0e7158093985e368022e0e5390e3370e2170e1380df3781d374dc
  | 6, 9 => 0x304f936cf8040f73d8583d4f4054063ccf2008a9024003c4f03bcc33b8ed190df024ec02c85160c8
  | 6, 10 => 0x98000005804cf92590440d0221501055002c41c1a8ff008fe3f4583f0fb3ecf80541524cfa2a415
  | 6, 11 => 0x22916454ea191142c44844c00449111b11043d0e0550d3e50c0090b0650a1710902c574210741905
  | 6, 12 => 0x37c002985c47802474583411c46ce04686f054c5000320551946000050b4009171605916d0c1b0c0
  | 6, 13 => 0x4a8e149d29008b819128055271a0e0321264942c46c02390074907748c2b4885c48520084b847c63
  | 6, 14 => 0x4e9330006c4e419065384dd364d5344cd3233896064d64c5304bd2e024690652d0012c4ac851bcc8
  | 6, 15 => 0x1ccdf50c000806f05542170cc504155013f3f8c04f8004c00016058008114f4022113c40c6c2353b
  | 6, 16 => 0x1648052d0b52802008ad171491594804d471914046c5c518000a0b95140b19802000ce1bd44200e4
  | 6, 17 => 0x1956099552f8025515302d5200151054b11015004d30024150014f46d4e2e069009115347753096
  | 6, 18 => 0x364241655e118d3008650015d0b0bc301440a002570b04115b56959054af560a64e5571580016019
  | 6, 19 => 0x198143b968024bb1a40959d6659415008bc158670256458d6258560100620511310120214961015f
  | 6, 20 => 0x160093645c0096d268c4070133e496054152106b0016c3f094430462156b5a8935a49a000bc008c5
  | 6, 21 => 0x5e9793217802577040150b176359755d1734717220815025710000932d702ad6f16d6e20c9b32015
  | 6, 22 => 0x608ed1bc810197516181000bc600b95fc9405400338c52d0a95f85c2117d16d7c0757b008b83c096
  | 6, 23 => 0x4118a5ac58618153386a2b8156258861d860b0b02780201d851a4001b015008ce610c021583400a6
  | 6, 24 => 0x25954f194055170546464c02648150099121557084596401563d8e0c98d01c150acb76318b00066
  | 6, 25 => 0x680d267cf005415678ca1551d6759c26c0202415160580551a170b466cc66693c6659800197658b8
  | 6, 26 => 0x6a0001e4854c9a72985c6985c3a9a56905b1b015250006882168c6d4904008056365a22d01568402
  | 6, 27 => 0x211b2260f0444156c5b0390c06bcbe6b86f6b519214f04e05c2d1913391c6b1ab5c587045aa6a415
  | 6, 28 => 0x191bb04dba2d0ef001256e46c2edb86ddab054153386f6d815000c63e402171b56ac586d0c06cd82
  | 6, 29 => 0x301c57108a36458708fb2a5c331440331c21710346dc17013204dbf6f9bd054f63d5b819870171bc
  | 6, 30 => 0x1cb3e1404346f055ca099c900009721c7024e050140024407193005c1504169054b95a00b050ee
  | 6, 31 => 0x299a56106d158bc2a55c73c00210c008081195ce1b1043bc6a1b5961bdcd0554004c691a5cc05512
  | 6, 32 => 0x54582145c76096154ab54d4775c681bd224e1d6755d419dd3748df5346215dd11a40917426525d0
  | 6, 33 => 0x5c5e50253b790a678c094490d4ac15165e27841d781df139de064787751c161dc4302876c32769d9
  | 6, 34 => 0x23df2300cc16c2c7c5f07bc192f05c7b9eb025ed024857b1eb7a9e92e5337a1e7798152ec6c00809
  | 6, 35 => 0x1fa214b9009f9161f82e1f77d8ce018001948234c8a7d81550453305837d45c7d0ee3e42b245f3
  | 6, 36 => 0x5c8cc2e0bc501ff000022ac95250bc530ce01802008027f86f055fd054a3160947f05359c00361fb
  | 6, 37 => 0x8120351c050554005458194584410e808643adf51782103d9f00009804b71658c3e5ce1a094801ca
  | 6, 38 => 0x1616334864410651a8bd8180900a071a415188ca0554016152818c7580846186f1b5756d40200a05
  | 6, 39 => 0x2e1f11ac15000461901c82c5c2f20a3e42c000152d028824801a8f92985804d040020836414054d3
  | 6, 40 => 0x649a20c00000b48461083cda8382a83415260c8808ab2d000830e7210d93716e16c852140005527
  | 6, 41 => 0x54400021a16e195e4943d61858e1700002098028585b692152e002334401600085213160c084a0f
  | 6, 42 => 0x624be8909688c15065975d6221ac00884b120a2087d29000fb878150540937e1d2161c3381586d97
  | 6, 43 => 0x440720090e8a8ce074d93162962228810582c41589d1c000b834e2670c581a4b81de25364753e415
  | 6, 44 => 0x214211a858008157dc96332238c0d90022f29ccc8b86c718021a4968b402332182e22c8adf038cc0
  | 6, 45 => 0x3e426194156306a49cb81be368d6346945c268150d4be046335d4858317a15e3248cd91b63148800
  | 6, 46 => 0x1bc642e009250116e4c32ec838e45b25a381705c4e80056c065ce378584615a1606419098832096b
  | 6, 47 => 0x778028f802300c03e63d6e0133c05a30d421c040504028f0fe0412c2d23b34d736f1cf8e8062f0f9
  | 6, 48 => 0x874000287c240008721c4f05007424c02064885ac723a86f198c510080314150563f10000000f9
  | 6, 49 => 0x531c30c887914850241509944008159108041026008ab0246f008a690c582c54b908c05905800a41
  | 6, 50 => 0x92815015f8220323b1492500244a4919070100462515c0240223c0292247918585dcc8208020b014
  | 6, 51 => 0x510092164f1649f1b0196100b0558c1ce4e81d714996193494630a600a4c00094330651585833a4b
  | 6, 52 => 0x5494024851b0582da50588001b409009e50258b0841c3e8151606d5b002214813e4a25a964159d9
  | 6, 53 => 0x2819f2e17636c5894d790140967e52064550545c05402568c1944402e01d00947194000d415701e9
  | 6, 54 => 0x6d587024c037c949560014c94055f760cb4056492511c21059055a7170059504e2e0091a56624d7c
  | 6, 55 => 0x96a592d0696e2581be572c41562d8736c551a96a302564e419364002582137810054000c8b862069
  | 6, 56 => 0x54fa054589825f979c33e85d62dc32e0f12f08b019382093f190029765c3017596d398c14900993
  | 6, 57 => 0x54d936532990020005c0b14726c151606998c0202662040154c9a23c0c504426055382d0c01a661
  | 6, 58 => 0x301155566b1a9752b5525d8bc2808319504008c516c15430029aa699a2670541958a662ba651b000
  | 6, 59 => 0x702701545c002309be6e208d04701537d1b9b5b80661652dbc054001a4152a4153386d4526c6ac2c
  | 6, 60 => 0x9d118888b89cc681b07549a720c97315c6846dd44c91c2f44c000c02f1039c5210545f7061f18c82
  | 6, 61 => 0x4dd6237e7a1a4644e8583f5304b81037d0c75279054409e0090ca77050bc9d821250599d4191e858
  | 6, 62 => 0x5424054029fe7e001c8591f02c485214154801c054b80027d2fa7c31400000571605c234f99ed1c
  | 6, 63 => 0x1945c195d46dcab54c6954a837c0ec1606f759d58ce822e59e172810c8092c413a01642006f249b5
  | 6, 64 => 0xa228754dd7545f88cc052144e32015a18c6a1419a11e12b4151b021014098d4770546f2158776546
  | 6, 65 => 0x3b8d3a34c5314150548520e8c30583a2c022e28a215b92593c4106d7ae4d024a6018b8009e9a24c6
  | 6, 66 => 0x1d0944b094199681be9200167a449336415a408505482a3c0944cb9a384e480021028a1b5f600015
  | 6, 67 => 0x1641516009054583be0380938098e82819f0241900a950700273a94368943141516651339cfa4ddc
  | 6, 68 => 0x54020b2075f4510a06da5c9405415054b437c941597c00802294c6a58ec040152502c0545c08009
  | 6, 69 => 0x2c458434ee01c091be9c401911729b00a9aa64ce2c42600983258b50240900815050a93e698160df
  | 6, 70 => 0xa78f9368590006f0998c530a9334d51018a0ca9d9b4263adc065cce1006501de505650214c000112
  | 6, 71 => 0x388f9025c9194bca8865669f766400a84c5488583000745ea0a7c000ac02064e32120f2d05c7702c
  | 6, 72 => 0x3e4008700000085302a5314052d5325e51d73d9138c40a902b1b61744400171620091a3e5f3a8d9b
  | 6, 73 => 0xb81021889883001ab762001be23a9d346ac025ae2217021a980033894084f916c0068d2456085
  | 6, 74 => 0x976ac2d274aadb2334c01668937eaa3f6a90008551d2b001ae62cf8aa1ad054c02e093811ada4040
  | 6, 75 => 0x7fab036402161713c6af299975ecb8251c4ab8be336ad1a53c250582d01504c000013338c6406405
  | 6, 76 => 0xa5cf98d81105480054932f08b1b4156209f018b137c644606a61cb4000151b2182f864366b175019
  | 6, 77 => 0x9b5780ac1055481204ea8f04e364d9009cf5ac827245928cb1acc530440070cc53f4b8ac8b80258b
  | 6, 78 => 0x15c4bc9458cf92c400ae0006f000002b7adab519456446b40005c2f596000c82bc693ac0b
  | 7, 0 => 0x3e6c61aac5b12c3302c2afac1b02bf9f86960826afa893c8a900abd02426af2bb30000ae8f909ab9
  | 7, 1 => 0xb3acdb32cb3c8f93001500802216b9562ca3000292415026bfb2402b10263cac5b22c72a40222dd3
  | 7, 2 => 0xb58c6ae402302d5b50efb3eb926e6cb4e9174d3874ec2b10562fabb074002fabcb4ad14e0f9b42cf
  | 7, 3 => 0xb82df056de01ebcb76da0242620edc9b41db4802b6eda0547a31ad905402b62d71eaa2afc8529958
  | 7, 4 => 0x1c0a9bb032bae9eba897300a9ba470056e8b9ee600147b942651c09098f9b91f7b8ee2322e107415
  | 7, 5 => 0xbe2f040ef760af6bd6f4172f3bc9f709800b0026bc6f02f41509997b16c4b12ef00813382eeb7aed
  | 7, 6 => 0xbfcbb382d1bf8a6bc2fd9b0709b40900802098f9b5681bf0f9bee8126c2600afab22c42f87009af9
  | 7, 7 => 0x1627e09a6d0566d000efaf703ba8701a4f20cac961f02b68dfc070024c096de896dc56ba0090027e
  | 7, 8 => 0x22ed9b6ac49f8582a704bec202fa6d2f85500ac50240258815086bdae4854b0ef21485bd8159626c
  | 7, 9 => 0xc28b83c821b101560b0915708c1c02b4458b6ec5c130680c1574e6c33015afc5809ac49e4f9b1705
  | 7, 10 => 0x8f216c81672bf300bd36426300f231800c2494002bc9f8c0024150266dafeec09826c2c15170f9
  | 7, 11 => 0xb14a9beaf9af2ffc4710be415b4ebfc3ebcb3f0e36538216b9bcac42fb09c34b4206c41b70cbacbe
  | 7, 12 => 0xb02c09b47a052f01c2f4c545caf714026e100b1324e7502587b76c2b6c020247abc0159b2bdaf712
  | 7, 13 => 0x548bb16e9302de61ed2026ba173161c2dabd2c4c306520706a2485b16daafec82c6bc366bd01e6d
  | 7, 14 => 0x1585c098590a31cc6f1a002deb1009026e9c6415c605cba2de924062a40009b17ba2c2b0c20026c4
  | 7, 15 => 0x3e458c80d916c70a042c172d1b105c1c026b82c100b1f05402b231ec767e160f90b1d3c08f9af858
  | 7, 16 => 0xc8f1f9f98421409026c53e67eaf2d5c6306c8adcbae814305c3e7219b0b4af3186d6d03bc8b
  | 7, 17 => 0x1bf212191cc1826c98009b42605725b12bf26af03e710c6cf9aff131c2e922d62aff2409afa4cac4
  | 7, 18 => 0x9fb2ab12d551f294e2c43e726c2c098beffaf309b286fbc2baaf45c009b516058bb66dca327b2691
  | 7, 19 => 0x5426bf27e2a4c69b48441e2d366dc008810572cb149209815162f92171fb3c020c821caeefae882
  | 7, 20 => 0x17026057040cabc252f900a6dae45c025d33c2c3c5f20afc5847138af66d0b1477debfb1b02cb67e
  | 7, 21 => 0x20710215d4026c40ae6d170ee9b4020858230026303062a6a23672e24af09b10cb14d9b12a2470f9
  | 7, 22 => 0xcc8093e494b5552162810540902547003316082622d1c002d9cb66d00015cc32fbaabc9d4099fb12
  | 7, 23 => 0x74c02b45d308426056bc9b6c23e409c2ebcaf40292733926c44e313c26c9a06c2b106900015b1458
  | 7, 24 => 0xcd2c4322c27c0c6332d7c90f9ce337b7b364b415b286d2fae3026ddcd6f9206c2b14589246930334
  | 7, 25 => 0x2458366c243321b100200ab94e026b24c0ae4092e6c5ce70226eda00a6dbbe7ebb009042ebc5f1b
  | 7, 26 => 0x9e2c50033cb48262049b04eec00a7e250c0056c9bb6c5c72f2024092f73bb290c00b3aae6e78b45c
  | 7, 27 => 0x24f2cf402b515273cf9b25cf3e71bbec0209b3437c119faec008f9364d902726be6f0c688bc8021
  | 7, 28 => 0xcf8692c47c3e67ec3cf9170f25033e09809aded005717af009be6dd7d32216719c03033e5f705415
  | 7, 29 => 0x26de1974200b1bc7c26c0e89c98bd3640905741d033f173020b27e05552bee6dc24020a18200b1b
  | 7, 30 => 0xbfac4172c30242882026c6415a8b44bf5829240202402be3434e0c83e42661cd9a8846b6aa29fb17
  | 7, 31 => 0x2f4b8500469b2e0024f9b2749bb08baf748ae8f9d1d8216328056c9d186fca02cb1745024d9b0070
  | 7, 32 => 0x163091e8a2d3002d1cd9268f93e74baef4a302d1b6858cd002a2400b54150270492587bec0226a50
  | 7, 33 => 0xd442600800b12d2b6b1a17070bb306172f93e49bd4002d3d58d3984002c59e34d024150089a50065
  | 7, 34 => 0xb26cf17ad83cb01c6e7ebca6daf009024c8b7a6d20f3b170beb680209881907222a6ba47f16092b9
  | 7, 35 => 0x8002ce6caae89a000153e6eaadc0900ace610093e7523333f4307a00343c367ed4b35bb2c4b9b06
  | 7, 36 => 0x60809ca6d5056d2a04001709bd4f2b2e26d098090242626c1c026c461347056cab0809472f24710c
  | 7, 37 => 0x3834229832d585817009bc2d2b4826d0b1709b04b3cce4302600aa2d54c00275409b4774ec43e426
  | 7, 38 => 0xb0703bc02bd8219b67e164f91eaa2b172e3e426c72bf026e102426b82debb31c22d0c9f8263cb1c
  | 7, 39 => 0x9b6bcb700216015b689bcfce33e5821a4f9387283e6d0216edbdc8b1c026c19f705706214a976971
  | 7, 40 => 0x9b3ebb27eb06ce26c9314d1c098092f869252f0163370275702469172bbaf4be054092e0212e582
  | 7, 41 => 0xb68f9bc11cbca6db82c4af40faf4029b469bf026b146fd3415d0f584e32d16026b1571076d31a415
  | 7, 42 => 0xbb4812c67ec4ad9b6b5b3e538b0138d6ac09b7595891f73cf93e6d531ac5af026af05604426aea81
  | 7, 43 => 0xae8020035f73ebf3e706d785cb5751d75d31a8112167e22eba0541509858b21342e402d72daae59d
  | 7, 44 => 0xb16bd055d3bcac40990b22edfbd2c447058b7f0909b0416d71b1356bb26d2a760b6649300a9bb317
  | 7, 45 => 0x2fb22cb7640240060b5100315adf63c1b5ad8914c26a2c58000541574c58b10003e6f200b612f815
  | 7, 46 => 0x8093beebb44c63e4c6cec58b16f0b145824cc617026d96d5206bab4305b04151c2c4000159b426
  | 7, 47 => 0xa04074e015b0c2bbc826d9ec4b6e910267cb2458d9858b690c0991f1a426b3ca9b0b5ca245c05678
  | 7, 48 => 0x576b3c2e5d0ac0cb249aeb2b3676a05400bc809b171fbe27eb166dda6c4bd8ea0571900368baf02
  | 7, 49 => 0xb10b447081afc94bec579b40909a6d16ca90727e2a6ba0af0609ad1db01502426b4717c08091a459
  | 7, 50 => 0x4335acbabe05409bc2c537eda00af200802c6f1bbd0f93e5d3d3cf20000961f5900b24be6c461ea2
  | 7, 51 => 0xae8023e76fd4b6e1bc26db415b0800c2748c3058172bc162c4ca00233015072f4214b9c305c30081
  | 7, 52 => 0x3e5d30005c00b46160b9b0402163043e6bdb38261a477098b1026c91bebab20a900026d641547c73
  | 7, 53 => 0xbb35cb71d3dcac509b5b2289bdc40274c85054c6138f921409027593e649b1009c2458af2cfb6370
  | 7, 54 => 0xb0c85194091382631892dd053210e0214099f885c1b1faf400b3ec5dcee9026ded8ec5b045c002db
  | 7, 55 => 0x2777ddaa209b02024c00240065053018850571daf2c402470dd5e3cef282a66c02415cd6ead305c
  | 7, 56 => 0x608d9b909e056da51cb9c6000d4efa00adba26811bcd922c217dc8122eeabde6c2076eb12e814c15
  | 7, 57 => 0x172bcc7409de6d53227e3e6d2de281c1ac4c01b59b1b7026c409ac31a40909af09b6d60980950306
  | 7, 58 => 0x9b5d316026c249bc69b5b46c4302c409a7ec0af4b25b700b7ab1702b4704b2af69b009b0abab12da
  | 7, 59 => 0x472bc09a79dd6c409ad51a409df0853e6da09b3bcb6d14e0113e6c1afdf7b9c5817279b72a2b137b
  | 7, 60 => 0x1a485b10f9c26c53e6cfb7eec008f961f05b6002548a61607a612d32e3179f8f920858b637d1706f
  | 7, 61 => 0x82600add2530902458bb45c3e4be1eaf80981dc0af2c25d3be4022f88baf17ec2b0fb04be9f8bd
  | 7, 62 => 0x2fd1c9b41509b1adeb15c0e89c085c214d9c885c17000170e02a45c21409af2f920481df982a273e
  | 7, 63 => 0x2d5b8302ba281c84c81a8d99b5c70770eaf2c3ccf21055871eb042f8260550ccd37fb26dade70c
  | 7, 64 => 0xb1458c6e814e2d1b6b48dd8b800306af249056bc00856056da94046c76f600a6d20402cb809172b9
  | 7, 65 => 0xc9885e0000cccb91634dafed5b3f11c62ddc180036681170c0025ba61ec4bac58c508bb55840a08b
  | 7, 66 => 0x2d2decec096df819f82600809a04150b0f90b026c0814a26c46d650008c64e0261727ebb2c4d6c09
  | 7, 67 => 0xbfed2add620247ac2415b107905421238f207015de6c4300f99f90cbaec430309a4481d52f202458
  | 7, 68 => 0x7b0009b0853e6c54e2c4c6c7a9fb1fcaefb0572a1a809c3a7e30318b6026b108509826c184e0a30b
  | 7, 69 => 0xb1485d4d7109a6dc246fcac00c7009054b809802c72d7054f99fad6cfb7ab1400c145c162bab133a
  | 7, 70 => 0xa051c20782bc0b1b0002b7ad3af0581e802470266087a3e73b74ec9216c4b1342b6b2e3e558bdc02
  | 7, 71 => 0x802b04263007a02681b18153302622cf9cbb0a7dcc0b200029b2f3e6d5a8ac5098efaf312b3e49
  | 7, 72 => 0xb134922e49098029b67eaec5b05333af00200b5bb5415af0269241cc5c58099879b5a63e47017362
  | 7, 73 => 0x54261e826a0485055ca05772af12cdb885b7eb7056fbb10f9024261735dc7ec4056c49f809430b4
  | 7, 74 => 0x5415b3f84aecc0c12ecbe6bd9fabdae982c581504426dfed56336fe0c263e681ca009b2ad5bf015
  | 7, 75 => 0xbb46db40f9b05d3c08c0af06931abcae6811626d0572fbc32109b044e05cb107a9f92c9b42621415
  | 7, 76 => 0x3305cb13851c138ae720c7c000427eb1400b6883b148b74cf9300269f8f9024f909a89b680204409
  | 7, 77 => 0x4f425c4e07d013b4ad682b1f51c1509ae122c15b5a6d9f9823cb341626cb0ec6afeb99b6d93005c
  | 7, 78 => 0x3e788c38c0c3eebaf0f9da058b4458608812e08b162c417387b6c3209b110085cb62d7b12a2e1814
  | 7, 79 => 0xcdc5c02719af2f2a8a6d298262f6c4412bd1a40273c0900ae6164f9052f7a8ae5c24269f80909b3f
  | 7, 80 => 0x9b469026a2bdb020b015bd013bcca9000693e6c426c269fa819b6f326c15e26e1b100619485008d9
  | 7, 81 => 0xb68819f809098029b6491c2f036426a24c0b6ac9c9ee51c302b167e00a8920ac51c2c52f6c81638a
  | 7, 82 => 0x3e426dd31ab16ecdb858bc26d5626db0f01008be1bc2cd46f2071589f8be58809db7479273dcb723
  | 7, 83 => 0xcd6d1122b9c7d8216000b60f2bc26de30029fad458815c5ebccd0b809abf0080060b8bbc2bcbc094
  | 7, 84 => 0xb16f13e587be2c9bf30a054f23c8f9c8f05c270c6d4f9a24262100905709c1b5216e7e5c71622c02
  | 7, 85 => 0xdfce09b2f3af78f20b27b1015008261e8f90248b470f937f8e162a20248b22eeb2a4c03e78dafca9
  | 7, 86 => 0x2171f1736e1651cb127e026c50031fb1026b482654af04327e0831136415300a96d6bfa8acf3e410
  | 7, 87 => 0xbc8099b02c9b000170c60a2c53005cdc9b5a26a225069b3c8ebec263005c5c6e93231bb84a9b7809
  | 7, 88 => 0x5509815ba2e9a06bdae402d6e6d9fa6d3e5589f93811b284309ba8ae1b407a2a40009aa2b7870
  | 7, 89 => 0xb586f2a402b62c500a6c3e6c11735009ac4c13902145c160b4a8869bc058bb737026ead6c021b4f9
  | 7, 90 => 0xe46bab1069baee0b3c69bec02ae88b502f3b101509b4304026b466dbc0588ec81bac9ac7e6d9b724
  | 7, 91 => 0xdd0df02410b4eca00a49baebc9f681bc2fbd68580081022e6d47ec47d015b12bcc8f1f2530409858
  | 7, 92 => 0x15e6d473243e415afebd2f80902469b575d26dd39fb2709800b1792268020272d0572704ed5c3084
  | 7, 93 => 0x9e47a2066d86ed6b10f91a6c5b16df215b5b40262c413ca726c240f09b939f8b89b4a9afcc09b6c5
  | 7, 94 => 0x61ef99b6f000826366fbb071622c8bc5cc60011cca08bb14923e55716138008c6af6a200ad5b3d0c
  | 7, 95 => 0xbed8217014161f7008f91726d0579631b01008202f809002cf9fb95be794214e002587b7ec509ac4
  | 7, 96 => 0x9f85802421bc8f2c7c6db205cb12a2382bc3e6d83e675be402b1b04054c6098779b6c5af002c5002
  | 7, 97 => 0xb0c83056ecda815ae67e4e0690013874eda2f9b521081a27973e6c9b56db24826b1709a06b7c845c
  | 7, 98 => 0x9b27ec5c023bf99beee7024bee611cc3858098583bcb8366d5b12da3e4811a6d1b12c4c6d38be000
  | 7, 99 => 0x36420216bd04409b7a6c164d945b113e40016002bb069b471b3e6efc1015d6538cd0091ab09c9b24
  | 7, 100 => 0xb26b206d1c009472c59f810b4ad2b3d873e5879b36dbcb092f46ad227e8b66d3bdcfcb4589b415
  | 7, 101 => 0x2a46aaf0583caf8cf4d92ec09302c4c6c00c6c02c6f9bd30a626f9a080c6b0b523c89bbad97b6002
  | 7, 102 => 0xd8ec91bf5c9b6a2aded03e45cb16c438009a26f9af0f9056c551c09c6703c05d03e469e7002be6bd
  | 7, 103 => 0x3e4f962edac7edab16d8b3ef9056890279ddd002b1415af000b2df7214d9dbacfb47567d1870272b
  | 7, 104 => 0x214570039e1678631abebc2c39b45c0576e160b992426054f93191c2f893c87751733bb0a7e026cf
  | 7, 105 => 0xa0400056a2b7826026c2b1400c26e0002dabb10c22c8eb508443289cb9829b7180085ccf982d1b81
  | 7, 106 => 0xd16d12145c3226e0540961e5e204583cac2b0c56b68b9d34c0e7ebfb151c09ac8b436a2171d00289
  | 7, 107 => 0xae858bb2c2c12f8433a1d3f79008f03e7a09f85cbf426b70f93be6d22f50056c3ccc00d2c159411c
  | 7, 108 => 0x2eeba054099fb37b16c4b16ebb46da0ac261605b214021bc263e72de46ca05458b47a2b00b8940c0
  | 7, 109 => 0x3e71f3bcb9b689bbeed12998402400018269f8266d45809ac45c48bb134dae85c00ac50706900ad7
  | 7, 110 => 0x9b720b05bb058be7a4be32916015161714e275e8c5c05400b108474c132e4efb3f060266da04b8
  | 7, 111 => 0xafc8570e89172a2d2cf26d66d24a6cb0b37c0893366a222eecc70f9c10140b39b3305cb6c77ae5b5
  | 7, 112 => 0x991c024092e32db2582b105c09ac409a8105494138851bc266081522f56e9483b680909b2f2a4f9
  | 7, 113 => 0x56c5be6d6b285cc3853c188b3bc0201ec4be5829b2c52f6780ac1d3e41d37c153e41521409b3cf9
  | 7, 114 => 0x214b1a2415e9afc0035d3bc09c767e1948550021ae82bbeed109ad5cb2bd366c409a819b6bd0006f
  | 7, 115 => 0xaeed3af31422cf9c0881b133e05584cd015162dab688b472d1b14b401eda22e899b45b1a7330aecf
  | 7, 116 => 0x2a826366dabb26d0990c3e4092f8d91aaca2e5841639cd46c51e815d3402b7415b0c0926853b0c81
  | 7, 117 => 0x170583e4be09b3ac5c26b46fb22eb9008df0989400ad1b645c84c85206b94e026b04c094009b9f3d
  | 7, 118 => 0x3e6b9af281b4409b7802250b9d28094e2babac58472c530363bc8df00351b488eaeb1722ebc9f826
  | 7, 119 => 0x20dd3da1d300a7ede8b117021054c009ae3ce8691a706b242c942f43027ec24003c938056c409802
  | 7, 120 => 0x22ef67df05b07193011c0188500ad4c8958caaece7f1530082563060246db72c4d8b03bc05809af9
  | 7, 121 => 0x3e40021469befa7098022149422c156135b9e2bd0566de66c3b285861e49b566dba90c09ac49fad3
  | 7, 122 => 0xdb4022173316015de0b8b6a7e208023e6f7c00c6b6c2609af03205bc127eb12de01800b1ac5b3c9b
  | 7, 123 => 0x9b7a86def01eb4222f72cb009adec41a4159b6c0166f0000001c2da2c4a900349c1826298a9364f9
  | 7, 124 => 0x93d3c020574c9b8cc027a920e584e09258ade00815098090088b
  | 8, 0 => 0x381f73e7af3e7ae3e4e03e4f9ebbadd93acb0b30027ab09809ea85ceaec0172c0027aadefaab1026
  | 8, 1 => 0xbc0f9eac0909815027ac9f8699fbb309baaecb7bec6eb3e4091a758d60f9ebb7bcc3b0cc026b0ac0
  | 8, 2 => 0xec758c5c26decf9c13abdbb64eaf6409ac53e409b026dea809eabaeb53b0b27303e77bec8c0cc37b
  | 8, 3 => 0x26daf6c43e764eb7aa09ac0098f91626cc10099fbb4b166d173b3b02bd2f6f8d6009ebbaaeb8f9
  | 8, 4 => 0xd9058026f0eacf9defac173b0b03b2d6330d636e09826eccf902758ebe6decfb4027aab1758d90f9
  | 8, 5 => 0x3e4269f826ec7b03e7abecf58cc2f83e76402426ea8f9eafb4d90f9b0364dec26eb026b0ad421402
  | 8, 6 => 0x9bb409baa00ac0172c5eae7e09b64eaac0d92c409b7beb45ceb3b3ecf58b08f9ebbacbacf9be0f9
  | 8, 7 => 0x5458ec0e06d4f9003065c7aaeb009ebcf93e7aded0f90245c5c7b2ebb6e3e409d935809b64024f9
  | 8, 8 => 0x3e4f9ec7ae3e409ea809b1009ecb7beabacd60f909bac09809b02c41637bd60f9d92c0c1a6c09ad4
  | 8, 9 => 0x9b6f09fbb31a7aadec093e51c3e469024852177b027b1d63643e6bcd605cec2d40277bb26c06d6c0
  | 8, 10 => 0xc5c09af402d937bec3ae024c002415eaac9ec009ea8262e7af024f9eacf9bc3043e45c026f009baa
  | 8, 11 => 0xaf3b002764eb3adcc3b2ecf6eb0058d60099fbaf3e4267de6c09bb23e4f9bac09003b4ecec5defad
  | 8, 12 => 0xd626d21426383b1cc358ec364ed085ec3b1eaac43e409eb6c0b50f93e7ac008c0027ad09b7b02706
  | 8, 13 => 0x9ad43e764163ab9fbabb53adeaabcb02c0b13b2dec6909b6ebe2c2d63b2098f9dbbac02409c1b6e
  | 8, 14 => 0x9a6debec909802ecaeb7dc260276eeccf9af026d63b3ed3ad7dc26eb67e09bae02409d92c53e7aa
  | 8, 15 => 0x85caf7ae3e6f0d92c5170c0ec77b008c0ec800d92d4eca7edbbaadbac0c5cc0d635809b04002c0
  | 8, 16 => 0xdecf9def7b9b3b12f7ac09869ebfac09809024f9d60bd00bb0ebf17d93643e6d4b52c5ea826b2415
  | 8, 17 => 0xebad4b0badbe026ebec002426eb826ec009098f99b7b4173abb1058eb426c137bea809b002616358
  | 8, 18 => 0xec8f9b526dbac26d9364defb2def6eb00f9bc330d627e027aabc3afed3b23e4f9ebf7bec26decfad
  | 8, 19 => 0x21458c1bb2eb36e056ebeaf6eec730d60f9056c5d63aad92bd5c6c0d63af09ad4dedb52f409eb3ad
  | 8, 20 => 0xc5c26301f7eafb1098269b0f9027aad93afb1764ec2d43e40909b7bb0058b13af0248509bae47015
  | 8, 21 => 0xb105c025b5d627eeab64bc2c03e4f9ebe6c1a45c17002173b43e4f9af026dbbb1ebac4eccf9173b1
  | 8, 22 => 0x3e7b2b105ceb009ed11cd63173e4f9214f9ebec5ed2c9ec4093e6d43e4f96d4f91700909b7b3e7ad
  | 8, 23 => 0xecec0300f9002d4098262e77b09ac0eaec03e77b09b04170090991cd62c0027b2ec66d21426ec76e
  | 8, 24 => 0x9b7b4ec3b409826b005cd902609b06ebb30214093e730ed0263e6c5eacc0ec3aa30358d93aaaf4b9
  | 8, 25 => 0xeccf9dec5c
  | 9, 0 => 0x91705c1705c3e45c1705c170f90245c1705c170f93e45c3e40917009
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 1 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 3 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 4 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 5 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 6 => checkCutEntry dom_7 roots_7 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
private theorem z5_176 : ∀ i, 176 ≤ i → i < 189 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 176 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 189 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176))))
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
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1334 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 1328 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1334 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320))))) (range_split (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400))) (range_split (range_split z6_416 z6_432) (range_split z6_448 (range_split z6_464 z6_480)))) (range_split (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560))) (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656)))))) (range_split (range_split (range_split (range_split (range_split z6_672 z6_688) (range_split z6_704 (range_split z6_720 z6_736))) (range_split (range_split z6_752 z6_768) (range_split z6_784 (range_split z6_800 z6_816)))) (range_split (range_split (range_split z6_832 z6_848) (range_split z6_864 (range_split z6_880 z6_896))) (range_split (range_split z6_912 (range_split z6_928 z6_944)) (range_split z6_960 (range_split z6_976 z6_992))))) (range_split (range_split (range_split (range_split z6_1008 z6_1024) (range_split z6_1040 (range_split z6_1056 z6_1072))) (range_split (range_split z6_1088 z6_1104) (range_split z6_1120 (range_split z6_1136 z6_1152)))) (range_split (range_split (range_split z6_1168 z6_1184) (range_split z6_1200 (range_split z6_1216 z6_1232))) (range_split (range_split z6_1248 (range_split z6_1264 z6_1280)) (range_split z6_1296 (range_split z6_1312 z6_1328)))))))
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
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 1760 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1768 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416))))) (range_split (range_split (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 z7_528))) (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)))) (range_split (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752))) (range_split (range_split z7_768 (range_split z7_784 z7_800)) (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864)))))) (range_split (range_split (range_split (range_split (range_split z7_880 (range_split z7_896 z7_912)) (range_split (range_split z7_928 z7_944) (range_split z7_960 z7_976))) (range_split (range_split z7_992 (range_split z7_1008 z7_1024)) (range_split (range_split z7_1040 z7_1056) (range_split z7_1072 z7_1088)))) (range_split (range_split (range_split z7_1104 (range_split z7_1120 z7_1136)) (range_split (range_split z7_1152 z7_1168) (range_split z7_1184 z7_1200))) (range_split (range_split z7_1216 (range_split z7_1232 z7_1248)) (range_split (range_split z7_1264 z7_1280) (range_split z7_1296 z7_1312))))) (range_split (range_split (range_split (range_split z7_1328 (range_split z7_1344 z7_1360)) (range_split (range_split z7_1376 z7_1392) (range_split z7_1408 z7_1424))) (range_split (range_split z7_1440 (range_split z7_1456 z7_1472)) (range_split (range_split z7_1488 z7_1504) (range_split z7_1520 z7_1536)))) (range_split (range_split (range_split z7_1552 (range_split z7_1568 z7_1584)) (range_split (range_split z7_1600 z7_1616) (range_split z7_1632 z7_1648))) (range_split (range_split z7_1664 (range_split z7_1680 z7_1696)) (range_split (range_split z7_1712 z7_1728) (range_split z7_1744 z7_1760)))))))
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
private theorem z8_384 : ∀ i, 384 ≤ i → i < 392 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 384 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 392 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 24 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 24 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (11575381361516930276 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128754__k11_aux

theorem PEqualNP.Outside.V_meta_128754__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11575381361516930276 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11575381361516930276 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128754__k11_aux.upper, PEqualNP.Outside.V_meta_128754__k11_aux.lower⟩
