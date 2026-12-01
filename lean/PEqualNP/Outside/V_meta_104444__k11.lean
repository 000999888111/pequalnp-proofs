import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_104444__k11_aux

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
def goal_120 : Nat := 0xffffffffffff0000ff00000000000000ffffffffffff0000ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xffc0c0c0f0000000ffc0c0c0f0000000ffc0c0c0f0000000ffc0c0c0f0000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xffffaa00ffffaa00f0000000f0000000ffffaa00ffffaa00f0000000f0000000
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffffffaa00ff00000000000000ffffffffffffaa00ff00000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffffffffff0000ff000000f0000000ffffffffffff0000ff000000f0000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffffffaa00ff000000f0000000ffffffffffffaa00ff000000f0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffff0000ffc0c0c0f0000000ffffffffffff0000ffc0c0c0f0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffffaa00ffc0c0c0f0000000ffffffffffffaa00ffc0c0c0f0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_120
def pairsG : List (Nat × Nat) := [(16, 80), (24, 56), (24, 88), (32, 96), (40, 56), (40, 104), (48, 56), (48, 112), (64, 80), (64, 96), (72, 88), (72, 104)]
def r1sG : List Nat := [16, 24, 24, 32, 40, 40, 48, 48, 64, 64, 72, 72]
def r2sG : List Nat := [80, 56, 88, 96, 56, 104, 56, 112, 80, 96, 88, 104]
def mpG : Nat := 0xfff
def pool6G : List Nat := [79268591198288, 79337042235488]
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
  | 0, 0 => 0xf80c7c36f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafa5d7c76fad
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

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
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

namespace S_62
def pairsG : List (Nat × Nat) := [(6, 38), (12, 28), (14, 30), (14, 46), (20, 28), (22, 30), (22, 54), (24, 28), (24, 56), (26, 30), (26, 58), (34, 38), (36, 38), (40, 56), (42, 46), (42, 58), (44, 46), (44, 60), (48, 56), (50, 54), (50, 58), (52, 54), (52, 60)]
def r1sG : List Nat := [6, 12, 14, 14, 20, 22, 22, 24, 24, 26, 26, 34, 36, 40, 42, 42, 44, 44, 48, 50, 50, 52, 52]
def r2sG : List Nat := [38, 28, 30, 46, 28, 30, 54, 28, 56, 30, 58, 38, 38, 56, 46, 58, 46, 60, 56, 54, 58, 54, 60]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [28648140187164, 46291394894904, 28682634143260]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1ded6f73
  | 5, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaa80002aaa80005500550055005500aaaaaaaa0000000154000001540000028282828282828284444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3b085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e03f803e78efff000001e031883f98ce6d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f53fb57e7befffa935a9edb5ad7fb9de6d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 6 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 6 := S_62.noCircuit

namespace S_93
def pairsG : List (Nat × Nat) := [(9, 73), (12, 28), (13, 29), (13, 77), (16, 80), (17, 81), (20, 28), (20, 84), (21, 29), (21, 85), (24, 28), (24, 88), (25, 29), (25, 89), (64, 80), (65, 73), (65, 81), (68, 84), (69, 77), (69, 85), (72, 73), (72, 88), (76, 77), (76, 92)]
def r1sG : List Nat := [9, 12, 13, 13, 16, 17, 20, 20, 21, 21, 24, 24, 25, 25, 64, 65, 65, 68, 69, 69, 72, 72, 76, 76]
def r2sG : List Nat := [73, 28, 29, 77, 80, 81, 28, 84, 29, 85, 28, 88, 29, 89, 80, 73, 81, 84, 77, 85, 73, 88, 77, 92]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [75956719524944, 23146741190684, 75922491068489]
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_93 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_93 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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

namespace S_121
def pairsG : List (Nat × Nat) := [(9, 73), (16, 80), (17, 81), (24, 56), (24, 88), (25, 57), (25, 89), (32, 96), (33, 97), (40, 56), (40, 104), (41, 57), (41, 105), (48, 56), (48, 112), (49, 57), (49, 113), (64, 80), (64, 96), (65, 73), (65, 81), (65, 97), (72, 73), (72, 88), (72, 104)]
def r1sG : List Nat := [9, 16, 17, 24, 24, 25, 25, 32, 33, 40, 40, 41, 41, 48, 48, 49, 49, 64, 64, 65, 65, 65, 72, 72, 72]
def r2sG : List Nat := [73, 80, 81, 56, 88, 57, 89, 96, 97, 56, 104, 57, 105, 56, 112, 57, 113, 80, 96, 73, 81, 97, 73, 88, 104]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [71576321548368, 71576455761993, 71644773693536, 79268608035152, 71679401867344, 45188447752248]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x13395f5b
  | 5, 0 => 0xb7c96edf7aa9aa2177281e4345c27d02
  | 6, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0f0003000300030003000300030003008080808080808080808080808080808000000030303030000000003030303c0c0c0c000000000c0c0c0c00000003030000030300000303000003030000c0008000c0008000c0008000c000803030303030303030000000000000000
  | 0, 1 => 0xc0c0c0c080808080c0c0c0c08080808030003000300030003000300030003
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x932605325805732655265405
  | 6, 0, 0 => 0x326505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 122 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff0079e47332cbfe007f00ffc000781f80030f3fe0000
  | 0, 1 => 0x73ffca3fe186
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5514722f9e4f332cada005792ffd424fa9f99174f3ff55d7
  | 0, 1 => 0x2fbffda374186
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd5ba44c86966c9c116a719580d96fa97
  | _, _ => 0
def CV : Nat → Nat → Nat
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_121 == dom_121) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_121 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
  scr dom_121 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_121 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_121 roots_121 goal_121 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_121 goal_121 := by
    have h0 : isConstB dom_121 goal_121 = false := by decide +kernel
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

end S_121

theorem low_121 : Lower dom_121 roots_121 goal_121 7 := S_121.noCircuit

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x10101010101010101010101010101010, 24, 28)] (by decide +kernel) (by decide +kernel) low_120

theorem low_125 : Lower dom_125 roots_125 goal_125 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30303030303030303030303030303030, 24, 28)] (by decide +kernel) (by decide +kernel) low_121

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 38), (12, 28), (14, 30), (14, 46), (16, 80), (18, 82), (20, 28), (20, 84), (22, 30), (22, 54), (22, 86), (24, 28), (24, 56), (24, 88), (26, 30), (26, 58), (26, 90), (32, 96), (34, 38), (34, 98), (36, 38), (36, 100), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (44, 46), (44, 60), (44, 108), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (52, 54), (52, 60), (52, 116), (64, 80), (64, 96), (66, 82), (66, 98), (68, 84), (68, 100), (70, 86), (70, 102), (72, 88), (72, 104), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110)]
def r1sG : List Nat := [6, 12, 14, 14, 16, 18, 20, 20, 22, 22, 22, 24, 24, 24, 26, 26, 26, 32, 34, 34, 36, 36, 40, 40, 42, 42, 42, 44, 44, 44, 48, 48, 50, 50, 50, 52, 52, 52, 64, 64, 66, 66, 68, 68, 70, 70, 72, 72, 74, 74, 76, 76, 78, 78]
def r2sG : List Nat := [38, 28, 30, 46, 80, 82, 28, 84, 30, 54, 86, 28, 56, 88, 30, 58, 90, 96, 38, 98, 38, 100, 56, 104, 46, 58, 106, 46, 60, 108, 56, 112, 54, 58, 114, 54, 60, 116, 80, 96, 82, 98, 84, 100, 86, 102, 88, 104, 90, 106, 92, 108, 94, 110]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [28682634143260, 83786930479696, 48713890680928, 81476237942864]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfb022fceef1d8f7477c76deb74fd9582
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00aa00aa00aa00aa0000000001555555540000000155555556aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa000000aa000000aa000000aa00000141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | 0, 1 => 0x2a802a802a802a802a802a802a802a80005555000055550000555500005555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5421906572180647216065432106
  | 7, 0, 0 => 0x5472106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0000ff07e03bfffc00001ffff0000fffff800000003fc001fff00000000007e003c3c38383007cfcccc1c1c371cb7fffc000000000
  | 0, 1 => 0xffff00f81fc7fffc03ffe000f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0049ff07e5395554000016df6aaaafffffa48255557fd241fff65500494907e51bc3c3939344fcfcccc3c3c771cb7fffe4a4ab24b0
  | 0, 1 => 0xffb600f81ac6aaa802dbe0009
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe20f5ce8d37497c9d208be0ac9dcc0d1a17fd5a86d2b30af4900c2cb4121a49914e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x10854
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 2 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 4 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 0 = true)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 8 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 8 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(6, 38), (7, 39), (9, 73), (11, 75), (12, 28), (13, 29), (13, 77), (14, 30), (14, 46), (15, 31), (15, 47), (15, 79), (16, 80), (17, 81), (18, 82), (19, 83), (20, 28), (20, 84), (21, 29), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 28), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (32, 96), (33, 97), (34, 38), (34, 98), (35, 39), (35, 99), (36, 38), (36, 100), (37, 39), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (48, 56), (48, 112), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (52, 54), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (64, 80), (64, 96), (65, 73), (65, 81), (65, 97), (66, 82), (66, 98), (67, 75), (67, 83), (67, 99), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 73), (72, 88), (72, 104), (74, 75), (74, 90), (74, 106), (76, 77), (76, 92), (76, 108), (78, 79), (78, 94), (78, 110)]
def r1sG : List Nat := [6, 7, 9, 11, 12, 13, 13, 14, 14, 15, 15, 15, 16, 17, 18, 19, 20, 20, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 32, 33, 34, 34, 35, 35, 36, 36, 37, 37, 40, 40, 41, 41, 42, 42, 42, 43, 43, 43, 44, 44, 44, 45, 45, 45, 48, 48, 49, 49, 50, 50, 50, 51, 51, 51, 52, 52, 52, 53, 53, 53, 64, 64, 65, 65, 65, 66, 66, 67, 67, 67, 68, 68, 69, 69, 69, 70, 70, 71, 71, 71, 72, 72, 72, 74, 74, 74, 76, 76, 76, 78, 78, 78]
def r2sG : List Nat := [38, 39, 73, 75, 28, 29, 77, 30, 46, 31, 47, 79, 80, 81, 82, 83, 28, 84, 29, 85, 30, 54, 86, 31, 55, 87, 28, 56, 88, 29, 57, 89, 30, 58, 90, 31, 59, 91, 96, 97, 38, 98, 39, 99, 38, 100, 39, 101, 56, 104, 57, 105, 46, 58, 106, 47, 59, 107, 46, 60, 108, 47, 61, 109, 56, 112, 57, 113, 54, 58, 114, 55, 59, 115, 54, 60, 116, 55, 61, 117, 80, 96, 73, 81, 97, 82, 98, 75, 83, 99, 84, 100, 77, 85, 101, 86, 102, 79, 87, 103, 73, 88, 104, 75, 90, 106, 77, 92, 108, 79, 94, 110]
def mpG : Nat := 0xffffffffffffffffffffffffffff
def pool6G : List Nat := [29751962908700, 56191445507128, 78164363462992, 46514952554848, 27716283409948, 78284757291104, 47378240904230, 25354388198428, 78258855552608, 55311314012496, 47343881297446, 78130137813065, 47396161605688, 77060556802384, 76094660829776, 48490905937692, 85981406974048, 78181546138704, 78250465827878, 78130609410121, 78250466949216, 28923034871324, 76094192164432, 55310977290592, 49542904434726, 73895169171024, 48713773304160]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 10
  | 6 => 301
  | 7 => 1307
  | 8 => 710
  | 9 => 46
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd703521dccb0a4c5998e2d578c91fc5f7488bf3354c5f0d521f12f721c79d2c519dcf1190cd793c6
  | 6, 0 => 0x3701c37136705411364d962f34b9af2434273985340ffebd331a16a1327ad12e3046035d2ecf15342c4006712c2646882c0b55da2a17ad102a04801329b05f1428bbb5232806c1db265f2619249402f5242c30bd23013fdf2247c5d421e918402119e9052073550b205d20be1f1c749d1e09e8df1d4a3d991c0145511a3c22a319d43e41196156481930adba19284ba618fa120917f6bf5a17c7785a176224c11679f3b211bfffe8119b943111614ffe0e9d00400dd15e800d1324680c822aba0c5304270ba9051f0b375bdb0a0a612c099e22460944893808b46e8e08842f7206d80214061a405d05d6ca4e044f42d703e2adf4030f92640229d7b000cd3c66
  | 6, 1 => 0x6d4ec5e76d3dd4c76971bf2368e15a4a6897a53568702a9c685ab2396717752967022811667e21e4665065466631ae7d6470857b64706d4761190ac95fbcea9a5f89cc595e7092b15d9535075cd8e8ee5c4f2d535c0c814d5bde2c915aa1626958ac7f07578f3c73577445cb569f2e1c568425a6565162f8556a3d42536caf9552c5de5e51a93ed3502a2f254f80e5724f23bcbf4eb5e7be4cb1e7d34a898e7249f74f804483c76c43dcad1e439e54e2438f24ff4267b6d24160c15a411b24683feef6cb3fdc1ef93fcf2fc23fa4a2283f1d5d3d3e28a6163dcdc8943bfe04363b690aea3b53262f3a161ece393cb7cb38d835963846918c37e2bb0737843ee8
  | 6, 2 => 0xab311213a8926eb7a76f4339a72a4ddaa6e6e3e9a692530ba6806dd1a55a897ca48c99efa4597baea2993d11a0270da69edb778a9e9e5d599c9436919bcb7fae9bac5bda9b69fad99b41eb6b9b2fb6a69b21124d9ad5ea269a39ec979a119a149617c5c395fcfd8c954cc2f694d9ad71943b823792b154108fc109bd8fb6f42a8f6dd0288f025e688ee5be638d98b05c8cdb9e198a9b6a0e88f472968878f9e38580cc9884f4c81b82bddb8e823de46c81e5f2207fd678f87fac04867d5de6b27c7e62af7bba9b5a7b358d517abdd54479079d4d77bd5c3e776d149776c3445a766fa9ae734e897272c96db5721e038c71aea89a710fb5c66ee75c656e00b287
  | 6, 3 => 0xdfcae0e0df9518d8df4548b4df295f8cde2fdf76daa2069fd9a77f0ed793f6f6d672aa7cd4e0ff46d34035b4d32854d1d2441d9ad1f42a7bcefa1eebcd83767eccc098becca38291cbdbb585cba784e2cb98b7fdcb5b1d1dc9439cb4c93a3d31c8cae16ec8237359c53ab1d7c4d011d6c4a6284dc360cc60c33dede6c30acfa5c2e3812bc0bb27cac0a7facdc0338615c02136febfda3397bf8d8499beeb09f8be43a54ebcb0bba9b9d26644b96108cfb8804205b8526765b79c718ab6ef4b12b5768b85b5741829b384aea3b124594fb0a7ac9ab0977c42b078066bb047b826afe0704daf7516bdae8e5462ae84c4dfade04cb2adb5d840ad2a618eac9832e5
  | 6, 4 => 0xfec9fc50fe73a906fd98077dfd4ff15afc7e140cf9ed595bf8d76526f8ce2a07f7b33ccdf69f1829f6386eebf62d4713f61bf7dff5c986aff33ac8c1f2e97e2df2affc07f00641c6efb6cb8aef4ff9c1ee4f43eded4af4c1ed27a060ecf4ddb2ecce7be3ec5d6491eae63772eadfc5f2ea031a97e81a7401e7a6e098e768ec66e730dd2be704dad0e6a74f96e4a3bb6be45a75e5e391c077e3805f3fe3577c44e2d2ef2be1adce11e10e99b1dff6dc35dfee9539
  | 7, 0 => 0xe150fb00df0ce4f0d783e9d0d732b570d634f9d0d5877940d51dd090d314a0d0d302e450d05d0f30cea597a0c22cb6f0c18f2de0bda75390b9faaee0b7defd80b6c7e5f0b691bf30b4ad1f60b37ca880b35b8ad0af09fa90aec1de60ad0f4b90ac3c2f00ac27edd0a731c6f0a61ec200a606dbb098f4acd0969881f095ced4b0940c2920935c21c090bc3260891d3ec085d631f08439c0e07bd20480741760d072b8fbc06efe27e06eb86ba06931115067f072805b5f86d05b46d4f05018f9104e120b9044f8bc20393a405038c13ee02d6b59702b507200217f6ea0210f54d01d9bbc601c8edaf01c0a2e70184448500e74636008cadbf0076f4bb002483ea
  | 7, 1 => 0x193264b5190d62d619011df918e5510c18b82046188ddd57187aa23a17ac0ee3179f56e0178e88c917650aec174d79111747fd4b174672a616f9ee2416d7bf321679f3b2166030cc165248d91651f184162a77ff15e7beba15c215b01591710e15809823157a2934153bfe36152e337514e61d5214415da413fc2c511385109f1381e6ae1351cfd3133976fa132d8b7312b5d2ba1297dbf8126d9114124b489e12177c8b120d0f3e11cf74ed11925abc11614ffe115dfe3111427efe11279cb410c61fff109bab8d107ee145106f59aa1066cc861023f01b0fd288970fb2c18e0f9d2ef00f7a366a0f1780f20f03be340f00ef090e9f10b40e9ae28d0e8dba30
  | 7, 2 => 0x26f7941526dda5a6267858ab2634f4c4263428a325f663cf25c9547825c8bcd825c807b9251ff9a02507996624bed1532490f63623daaaca23cbd7ca23bcf68623a0fb17236c03ce233bb58922c9928a226f8be62239875a21e8668921c1a0cc2169b057214186472116864820d44a1520cf6a4720b904b820a9d5a320a3fdbf208cfc252086e9f020784d89205b4efb20525893204dcd231fe02fab1f989a2d1f4709081f074e8b1ef8e0651ed15e401ec773911e78be8a1e22fe391de50b0d1d79596f1d63285b1d37d14b1cad04911c98c68b1c1b4f211c0da5871bce40da1baa94c31b8667f21b6db82a1abab8251a9649ed1a05dbac19f6988819a7c30b
  | 7, 3 => 0x30fc9c9530e7574830c1874830bb44653070eca3304603d92fc5c9d62f8cd8d72f6d5e252f41b4ad2f3605002f30353c2edc79862ec2fd5d2ea2529b2e802f4d2e4893422e2e78a52e2d98992e1b1a982e10974f2df9b0962dd1e7c02d8fa4172d8598e42d2e7d9b2d13142b2cc663a72cbc7aba2c8965cb2c4f33532c46766c2c1954252c09cb8b2bf013192be83dee2bba257a2b92157d2b743f682b6f5f9a2b57f9062ae907422adb17f52ac54a292a994cca2a84f4352a6230c02a5c92ff2a23497e2a11410629e3487529c92c4f2931c029290b1ed128c575b7289cf0c8282aaa3b2829122c27e8e7a527daf619279510072757f5d6274327e327081a18
  | 7, 4 => 0x3cdabede3c510c743c2e3a943c0b4e913bdd40a63bd6e5fc3bc25cb53bb7bdcc3b989cbb3b8dcaae3b89fa593b5e58883b3596cf3a47717b39e2f53039667585395d73d2393e2975393cb7cb39319ee83927368d39042787390150a338fe333738b7bced384b60d238460891382f996a382406ff38087fa737e5da14378487de36eb9b0236ae2358366f70bd364a85543633f712360bb4e535fecd0835f7c69d35d323af3588fc953580e82b357a787a353188ad3524f826351685cc34dbcbf634c341a134b92a0c34a6bbf333abf1fe33aaa62733a2557d339771493352c3963315346132c67f74328181fc31fd01b231fa49f931b11721316ec9ce31400f67
  | 7, 5 => 0x49a8dea74991c11b498c6bec4966a7df496638ed49657b2249485ef248c3ef1c48addaa0485b9b8f48471d1647d4fca947bfe51347a0ee0a47839bf64776b23b472c79c246dbfe324685813f4666328c46533b7a463687bd463433174546a41044b5fb6344a83e894483c76c446036eb440e2e5c43f8f18043d6326943929960438943f4436df6ca434e2aa44343825842d1484942c3fc52428bfec1427466a44234e40241ee1c4e41add908417fc09440f3479240bcf13f407773e13f8ec7693f67d1eb3f46b1463f0ca2f23ecaee313ec585cf3ec2225c3ea6761b3e4f1a803e22b2093de444533dbcd7213d9558c63d87d9ec3d6d90453d3fa6333cf239d7
  | 7, 6 => 0x580c7d57578522c3576d74ab57105f875705487256e7dcee56b3893556832d615682f50d56504a185648d1e2563d0efb5595cf5455645e6455451b4a5506e36754ff352254d6a6b05463fdb5545a9bac54323c225414b59a54145e4553d021ab536a91e2531d9966530a146a52f9014652f4068052bede4351f3d5ae51d1fa47502950cc5025c54b4fdab0ff4fc893494f23bcbf4f09e4544ec9c2a14e2939474e04f6154deb255e4de81f684daf738d4d974eeb4d32f97f4cdeec904c37c6724be803844bc468224bb054c54b96cca04b526d134b49022a4b032b994afd9c0d4afb74aa4af7ca634aa167104a43093d49e8f9bb49dd75b749d8bf4949c3ddf9
  | 7, 7 => 0x62750143625362f76252acaa61d0533a61a49db9615a5d37614341506105ed1760fcf789603ef224603d677f60171ebd5fa49b895ee5f0345ec9502f5e7a70745e0f10115e0501665df8053d5de5ef405dde03f45ddd122b5d9a97c35d7c42285d6411ef5d4a518f5d378f395cf5910d5cc3198c5c8a03075c79e6b45c6f06355c5e381e5bf9ce315bf0fa2a5bde2c915bb5aa935ba7b3515b3c467f5b21f82e5b0e71645a9addfb5a9ac02b5a91c5055a82492a5a5319465a518d535a3f1ea55a3b4e505a25d20559fde2ca59e6eac659e5781759ddbbe259a76ea1594ce299593190ac5913de8959131a6059091d7258a4eb6858712b43585f81d55821f3d6
  | 7, 8 => 0x6fc74e8e6f5514796f0d31046ef1ab4c6ebf09566e93a4626e81ef256e36c65d6e295eb96dff6f096de78ef06d71e4736d71b1516cf2dada6cf2a1fd6cf2899a6c64bf5c6c27a52b6c0ef7276c0e6cfc6bd7c96d6b7f01cc6b47c2456b2975c86b04a4196ac05b686a5d6d8d6a3560ea69fd81c769ebff5569c0783c699281f0694cec2169214476691a65c768c920746884795d67fe436467ba188f67506bad674794956730a59066e9484066b815de666ff89a665459e0662ec6246622f0a9661cab1866028f3c65fb578f65a3f96a653b971b63f7f80763ccf71a63bab28b63a10d95630a18df62fa3f2962f2ad8e62d1bbfe62b8b0a962aa4577628ff35b
  | 7, 9 => 0x7dd0fff87dc3de7e7db546ff7d996a0c7d475ee27cff4c067cfc958b7c8e66227c0960437c09507f7bf7a0887bf4613e7bd4fcb57b92d5907b6994847b4e4f277b3f20127b2ffd067b286e4b7b2246947b0f8c157ab58e727a9af9cf7a3ecb9479945916794318fc78af36c1788f0fd9787a557c7816723377f5cd5476b37fda7664c19b76048d3e760302997596029f754e146e74cdec9b7481677e7447234b743d0d7a7415c86473e68f5273c139c973a2ad4573803e2a730835df72bf3727729e38b7724ed3ca71ee1d6671c4e781713c407e70f0400270e76e8670dfdc7e70d40c7e709b34bc709007b3708c04e07047e4447043eebd702172806feb4696
  | 7, 10 => 0x8ac96ee18a891d648a55d22689f3052f89e3b78289ccbaf589b5f81089a494668994398189188cf688ddddb188dc4f8288cdd0f988a5e1be8863d3d1884a06e7883da61f881bae0987f733d387ef607b875bae168739ef8786e9adc286d4761386d2dcde86a57798868b433b867d885d864f6fe9860989d785caad4c8596de7f859514ce856969d584c88668848f9194847892e4845e76be84554d618450dc3e83fff40483f37ebe83bc0cd483a36f53836a57f8828287ca8218446381c5efae817ed1328168d1ec81141d2980b9fb45809a223980945194805b9837802f8b5e802b49f2800721cb7ffcc4f07f6653577eeebb767ebd748f7e5bbcb07e014e3d
  | 7, 11 => 0x98e9397c98e464ef98980c9198935c5e984822e4983a80e4976f57a3972ba9739725890997202e20971b8fdd971a6f759716bd0296ec295d96c8486896c38503965f42d89612278395d1348a94b45690943b823793e5cbe9939971f69329b46892ee61719254013c9248a4349208ed7491f4a8e391b3dd8a91b217d3911a7cab910866ae90fc68cc909417779043c37b901e67d3901717e1900cdf749004c8ca8fc3ac9c8f89be728f71a4c18f7116658f5388368ef542b48eb62a0d8e8f31768e756af48dde53a18dc931fe8d4c72af8d44168d8d1a424e8c8f94688c4661908c0c10e38bbaf12b8b71a4718b34b7658b26a4c38b1613538b0637128ad8f922
  | 7, 12 => 0xa5eb437ea5b7b460a5407afaa52edc54a50529a1a500c3e0a4d55030a4c49112a4baddcea47572e7a450281ba3ff13cfa3fbf24ea3c60b20a39b1c5ea323c780a2d4b0bba2ccd645a26a4718a1808c45a17419bfa11e80c9a0c97d869fd19a899f7181e09f6208409f473ef19f3403d49ef5815a9eddb0b79eb668fa9e6d2d9b9e1e2fe69e0341399dd8ccc79d67084a9d1992669d0baa739d0b531e9cf0eb489cbc98229c9822559c8253ef9c7cc1539c444d279bab27c59b92527f9b680f909b3eaee99b0d9c679b0cbe509afabf3e9a8db0ae9a552cae9a3e72399a1ae87b99ffa31e99d4205d99d39a8b99b366eb9997dd09995cf4a1992c23bd991dcefd
  | 7, 13 => 0xb2115aa0b20a6775b209900cb1f69d32b111bd77b0de1c51b0a1dc5ab010d0e0b00e470faff77273afdf39f1afde529aafae72acaf9c5338af91e392af7c2f46af750a15ae322b3fae30b330ade8777fade04cb2adc0bf04adb2e3d5adadf1bbad88917cad7b7eb6ad5428b2ace5c93aac9d4b7eac82173dac65906aac5bd2c7ac5b9d1fabef5dd6ab915a7fab4a57d0ab40e85faaf7b587aa9420a4aa85986baa1d5a1caa0b4670a9e134e3a9c70475a9b78b09a94db1aca92d13a9a85d9abca84df81ca8472532a7f7c580a78f31a8a76b286fa7699ab9a75735b5a6f4aca9a6eefa16a6b712faa6a8f0bfa69dcc48a6563c48a651fbc7a611727ba5ecd2b1
  | 7, 14 => 0xbcb12837bc7dc022bc56d4cfbc53f60abc21c0afbbefa7a6bbd88bbfbbc3745abb4ccc45bb08f23ebad43c93bac357bebaa00935ba99dcc8ba50d2e3ba1c2499ba0d184db9be1247b9b41c2ab94cd0e8b8eb408eb8d1f8d6b89a4bd5b894dea5b87b23b3b866699ab80069d2b7fe05cdb7eddc70b7e32fddb7d46b43b7b5fe2fb795b8e6b78e6097b78a7264b70585bdb6a0808bb6925245b671a382b6348951b626b41db5f7653db5f03dbbb5e996d6b5a4d64fb5a3bbd3b55bb435b54488cab530286ab5179399b50cda0bb50ca888b4ec0e2bb48a66c7b363f10bb335e757b30675b2b2e2f42eb2df2d80b2d0ee38b2c32d25b2b73e45b2b322e4b24ac5ed
  | 7, 15 => 0xc8a88f48c87c1f51c861f688c84b8a25c811f812c80e3263c806fbc0c7e7b523c7d6f5bac7d422b1c7548f06c6ac3bd8c653c5f0c610d8dfc60e6541c5eadf37c5c6048cc5c38ed1c5abc950c50741ccc47e3942c4449004c3ec82f8c3b68ee5c39b3570c32bd696c3246cf4c31e5a8dc2e3812bc2e1893ec2dee86bc2938dd3c22e55eac217ba22c1dcdf04c18604b2c17e92afc14075dec11b9b0fc10ff2eac0c41093c0bb27cac05d6bb4c047c27ec014ce4dbfe9d392bfdf6843bfbebc3bbf6c937fbf6b2baebf666e46bf3fd4d6bf071140be874e86be70644dbe4ffcfabe32d5b9bdab94d2bda6d551bd8f8998bd67066dbd2e868dbcb499b3bcb49530
  | 7, 16 => 0xd58d2b10d4ee1634d4ac1b9bd44b26c6d40d082cd3eace02d3c8e790d3b7d188d3a750bdd3984e2ad3498514d27dc9bcd275bea4d256b5f8d240b5b8d2306997d1b12bfdd18f7827d168923cd15ac8aad140a754d0b0ce32d0af28cfd0563805d045cd86d0298d22cffa1899cfcce651cfc95142cf8088dccf765337cf007eb0ce860bb7ce76ec9fce568438ce522e14cdd53e1bcd9d804ecd955fcccd7b9949cd338326cc88d239cc669e25cc6437cccc5c9d4fcc057ca9cbc5e90bcbaf31f0cb84bd7ecb7526edcb37e1d1cb308965cb214f4fca8e7d0fca6e87b7ca4e20e1ca3a5173ca272c69ca100e84c9505111c945605bc941ff93c9363893c8bc9a67
  | 7, 17 => 0xe0d23776e0d06929e0b26669e0a04c60e0951d45e03b31cce02fe6a6dfdd4bbcdf8a22f0df75648adf3923bedf32c877df2f56a6df0681a5deea97d0decb2c63dec6529ade8a0d08de50faa1de1a2cf5de1622acdd99ddf7dd191330dd18b4c9dd17d239dd0150f1dcf6b634dcda2a33dcc11cffdc71d6f2dc40dd8fdc198727dc185a64dbbbd8b2dbb721d9db57c61adab1d0d2daa0fb9dda9c6c3ada89dfb6da706628da4cc548da222d67da117184d9ec8cf9d985908ad98405e5d969bdaed8f3d34cd8c55910d889e4bdd8233b4ed7fe70a0d7835ce7d74b9fccd73a597fd739dc77d723b091d70c6e5bd6e6c563d69cffafd66a4724d6132763d600ba5d
  | 7, 18 => 0xed565736ed07d82fecf4ddb2ecf1a046ecf101e3ecc76811eca9b022ec772b3eec63bf3bec4ed445ebfa5a3aebe4d71deb22e140eb1cbbc8ead28c38eab159a1ea72a264ea267ae4e9da155de9d2a346e98a8d23e963a711e9035520e8ba2248e85339ade7e1bd1ee7c3e431e779f7cae70272e5e6d22a40e6b84fb7e69c1567e685ffaae65dfd23e65869afe6503b9ae62ddff3e5e5d6b4e5d3c32de5abbc3ae592816be5661d35e5519e69e519a276e4b166d7e485ba91e435a3c2e403b329e3ae8bf7e35a96c8e330be7de2f14915e2c330a1e2aa5bc4e2a5312be2a2270fe267e2dce1db59c8e17f25fde172a024e15b21d8e144e1cae0f8803fe0f4afea
  | 7, 19 => 0xfb0084e5fa7c244efa7701f1fa6d2ca9fa67561afa4c8d7ffa3c8d38fa06cc4ff9fb3edcf9dc8960f9ceb346f9c94e43f9807218f9573119f94dc031f93f3d9ef8e643b8f8d54773f874c9fbf86ff6def8489a2df7f01294f7ea53a7f7aedcd5f7a0f4e2f7a09d8df76c416df7215584f6ba9977f6ba4b04f62d4713f59009adf51b9b1bf4d3bca8f48dc47df44badfaf4216b0bf40fc289f33745bbf3288bb9f30616abf2affc07f2a5904bf295e96df28d7bd8f23e7812f1e57f38f1b5788ff19ff405f0b138d6f0980234f06eead0f04bb18df040f900f00d32aeefd70c9eefd50b66ef62260bef189e53eeefc172eed78092ee9f484bee587d50edb1d2a7
  | 7, 20 => 0xffb09ff9ff8e117aff797c13ff68985bff487173fefe2cf3fede07d0fe8e9fb3fd9c6aa0fd59d46cfd31deb4fd1e2335fc821ce0fc6a6169fc5978d2fc23983dfc1d4b35fc09642efbc92630fba767a1fb9fd784fb86f4e9fb694212fb2c27e1fb1de899fb0e9d19fb0291e7
  | 8, 0 => 0x144d75e413e03d4013d5d67113b0aa691398ef5013525e1413172ba71297dbf812859ef0127e0843120d0f3e12034bf411aa665d10fb98ac10cf47f71023c85f100673930fe2df3e0fd78a7a0f6354fd0f4b63b70ea43b7c0ea2ab780df8ccb50dc3730b0dac57240d1f0d050cd5cba30ca807f80ca67d530c96cc030c8c6ab90c7be21b0b0609310abeb7b10ab35a530a7c280e0a7b81a90a79ceff0a6e173a0a4627ff0a2c15650a1fa6d60958a75707778738072f7f9a0703f3cf06f8520306eb5efe05133d1404da4117048b09aa039fa6b5030b9f2e02c61e3b02b2e7c002b1e7b6029f3d030286ed4701dbcf0801701e9d0163536b006724390028e6e6
  | 8, 1 => 0x2b57d14a2adb030f2a92cbe42a6571862a4383fa2a23fcd82a134ad9299e18fb2993b03c292cd5a028f77bf628e43b1e28e371b928d33cda283e12892770017727335ae826bb18582629e4ba2603f20d25cf8ed2252c39f925050bbd24582c8423c8f7f122cbe4a522643afd224ab559211ed87820d44a1520413c61202a4f9d1f714bb31f598dcd1f233dd11f074e8b1d48f2521d29cf891d2594431cf51ab41cad04911c92f1f71c4f95081b7a5e6c1b2c93f61afe2ed51a69146e19dac72519cec22119adf713198c7073194af0fa191da05119056fde18f6971718d249fc1783eafc175364fb168f19c11634e8be158a5a4a1519c45214e4c63814675938
  | 8, 2 => 0x4129e34b40cb005240bb73744005044c3fa2db913f3c68383ea9d6383e70b6583dc259163d421e443c47a3c83b6409d33b6203c23b5e58883ac240543a909cad39a40a08399a377a394fb8b4392c4c5d38b598033842a06a382406ff37db8c59379bce5137839df33758d8c136c21e2335d77e8e357b37053532c137351f4ba5351f28e73517af4534a6bbf3348ca95933fa8a6f33af252d3380ffa73271372f326090e2322fe9df321af59831e4c1ee31b11721316461b0315b8c383158e5f73157935130f8a76830be63352fed1c872efb36e42eeb9d9e2ee480802ecb0af82e8161812d9095e52d8fa4172d137bb42c6d94d32c54b4db2c07c3d52b760615
  | 8, 3 => 0x57b36da4555817c95464510053af9a6d53ad0ab1536d36bc53580fea52f4ce4052d9dbb352bb119b51e8ca4851b693ab5193eedc5184b15050f2b44d50af687a4fd860234fb656414f3dc68f4f23b3f54ef8d9b44eca5aec4dc8e0544d2c78994c5ed48b4beff0934bda97b44bb054c54b9d19a84b9cd3284b7de2204a225d604a1c65924982a83a4974c047497468f248c49ed0488128734875c7144824f9f147fa03ff47e2139747aeab8247aa86504763d5124747e7a84729fcca46a7880d462e36a1460f732745c4a49d454ab35b451c491b44cc331244a1f9124483c76c438943f4431145a44273a13c4210a9cf41f8ce1441bedf384162137641579f7d
  | 8, 4 => 0x6d7021b16ce1db266ccba2d86c7230226c3fb0cc6c3d4dd16c2af9786c21c35c6ba28d866b6945db69a020e969214476691a3e0b68cac95767fe436467c3833566ef426166b9e8b766a00faf6633c4bb661c891c65c297b665a9e55465a3f96a6589e6d0657e3cb1641f140363c0dad362fb68196256236e6252acaa623d59bb61c4ca0961437d3a60de9ed75fe8db155fdbcaf95f9c88fb5f4c0a025f2c42f95ed814615ec4e5225e7a70745e46c38d5e10b92b5d2960755d220a4f5cf92bd15ccd19515c99a7b05c2d37a15b104e755b0a368f5b0107145ab1743c5aa50f235a7855765a659f515a3189ca595bcad859287c4758d9d41758afec95582b812f
  | 8, 5 => 0x8679d8ee85d3cf8785618e7784554d618379858d8319792382912c5381a96b4a81825f16815e91d780bf2f2980761e008059a2527ee8f9c37ee6df907e29b6107dc3de7e7dbe67387d6c23487caee35a7be7163e7be224367be06ce07b71e4607b6994847b4f81ea7b0410d47a72d5957a4a86af79fe75a079eed83c79eac4a4781bbe887761408c775fe21d77180559770394487680845375f5044775ae762f75a3384475460ab47506df3b74a1af3c7433b9e774202eff73f2d57473e2a59b73d65445739aba4d737eae2a7349f806731551ac712eded37124643071219ea5709007b3702538916fbcfbd86e9f6f316e99fac66e80cff66def1a866ddf391b
  | 8, 6 => 0xa01ea3699fdffdca9f7083209e80c2f39d5b548d9c8471599c702a6a9a1ae87b99f35381999d40fd98a02c339856c76d97a08bf0971b78fa971a6f7596bfd52d95f6170295ccbce59575775e943c37c093ef512a936e5d7d92c712f792251e76916cbbed913ca0a8911a7cab90e558af909eb996906cc8fd9016997d8f7e85b78f76f72b8f50254b8f1371988ebcff4e8e53f6198e446f9c8d8d8c8c8d5dc5be8d3fc2168d0962348cf9d90f8cf5db518bfe1f158bf9ac1f8b313f378af104c38abc432d8a80765f8a59084f891d8b7388e3923388d988be887fc317878f7c008754b390873abcfc873a781286f6d09986b12f5d869920c386870b91867a8758
  | 8, 7 => 0xb7f3667ab77b7096b777c4cfb6ec6992b6e81122b5c96880b574d8fab523ad4db521d7e2b4c678f3b36f1e86b359fd8cb3294770b2f97e81b2eae545b2de2e72b21132e4b02a5e0aafe6373aafb0dd90af1e1cf4aea6f46eae97cbcaae320383ae0204a9adeac070adb40031acf5c393ac857047ac6a2aeaac65906aabd1ae2fabb18747aba938e9aba72f48ab8343f3aaab0016aa913bfaaa83b7faaa2928b5a990779ba9167427a8f285a3a86d7689a7699ab9a7325707a707e295a6ca2c42a69ea38aa693bdeea6132c8fa570bcdca53e5d47a51d260fa4dddfcfa3bc95ada3a5a005a35d48d6a2dc573ea2bcd0bba23a47c4a22ad984a1227608a0580e3a
  | 8, 8 => 0xcb9ed109caa8a944ca5fb61aca4e20e1ca247a61c8b37184c8056c20c7d6cdfec749d4ecc610d8dfc5abd254c57e8c6bc57678aac567de5cc4c3a943c42f1e97c3b68ee5c39c7c4bc397ce49c35c2706c30c1d85c2938dd3c2935bcdc2797b39c25b793ec24a4dcbc217ba22c1c7c6d9c13ca045c0b1d38bc068b8e9c01f313fc007f3c7bf6fd654bf45b7d7be9151c1be3cff8dbe388ac1bdfb7090bdab94d2bda79e73bd919daabceb6dddbcd86f7ebc61b383bc358b80bc25a7b5bc234ea6bbec2fc5bba1d803bb73ec4ebb314856bb004d94baf6b536bac7e909ba7e2584ba5dd02cba193071ba0d321fb9797ea2b917cd8fb91526ddb8a6039ab88be143
  | 8, 9 => 0xe5b3348ae56d3d5be5439b84e4ee52bee3db6be9e267e2dce25122e0e1b418c1e144e1cae0ad28e6e02ff8c6dffc3c88dff6d8e6dfed4645df80c0bcdf7e4a35df632782df333469deea97d0ded08536de635fcdde1a2cf5dd2676c2dcda0277dc3c4b8bdbfc84aadbed03a1db9cc1d4db6181a4db194a79dab1a916da79ad23da3bba91da117184d92f797bd90dbaecd8bf007fd866e599d85153c2d8233b4ed7dd553cd7575791d66298f4d64c5e49d6324223d6069045d54d50f2d5489e97d4289873d4029aa7d303e22ad2093797d170931fd134612bd00e7b05cfe6e6c3cfe6bf07cfd519a2cfc39cc5cf7e006acd9824e8cd8669b3cd3d5fe9cd1d64af
  | 8, 10 => 0xfe1aa226fe120a71fd7c02acfcfd74c7fc53be82fbdf11d5fbd7cab9fbb7c077fb615ed6faea3f8cfa551912fa46cffdfa3b72c5f9305a69f81e769cf7e6fda7f7705476f6ba45b7f65a6128f5d284e5f52ca743f4eb2b32f4ea3e47f4e5aef1f4d26aa8f4a87c20f43e127df3af6996f2d80fa1f2806609f16dda4df1551f9cf0c94cbff02010b5efd70c9eefac982cef83ac5cef7f5168eeeb9debee5c5056ee573222edc89cd9ed235708ece089b5ec4d3744ec02065ceb6e52dfeab83054e9ece1f0e9b0e5b2e98d012ee955a311e90c618ae905cf20e8975068e86d6cd7e86b9dcae7b46f4be7ab06f8e7a23e5ee7489cb8e6dd75bfe646e807e60659a2
  | 8, 11 => 0xffdc5800ff8a339aff86af3aff42f187ff350b83fea82cdd
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fe2409462e0183b01dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eaa83b7faa11191f4904481bd867a87587be7163e6e80cff66aa6156163e0daa35e7a48b85c4f4d0e5c19f3644d8b8bdc4328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272a92cbe419d93785158a5a4a1467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffaa00ffffaa00ffffaa00ffffaa00ffffffffffffffffff000000ff000000fffffffffffffffff0f0f0f0f0f0f0f0ffffffff00000000ffffffff00000000ff00aa00ff00aa00ff000000ff000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccffffffffffff00000000000000000000
  | 0, 1 => 0xf0f0c0c0f0f0c0c0f0c0c0c0f0c0c0c0aa00aa00aa00aa00aa00aa00aa00aa00ff000000ff000000ff000000ff000000f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0ffffffffffffffff0000000000000000ffff0000ffff0000ffff0000ffff0000ff00aa00ff00aa00ff00aa00ff00aa00ffffffffffffffffcccccccc00000000
  | 0, 2 => 0xff00ff00ff00ff00ff00ff00ff00ff0000000000555555553333333377777777ffffffffffffffffccccccccccccccccc0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f000000000ffffffff00000000ffffffffffffffffffffaa000000000000000000f0c0e0c0f0c0e0c0f0c0c0c0f0c0c0c0ffff0000ffff0000ff000000ff000000
  | 0, 3 => 0xffffccccffffccccffccccccffcccccc00ff55ff00ff55ff00ff55ff00ff55ff00ff00ff00ff55ff00ff00ff00ff55ffffffffffaaaaaaaacccccccc888888880f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffaa00aa00ffffffffaa00aa00ffffff00ffffff00ffffff00ffffff00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 4 => 0xff00ff00ff00ff00ff00ff00ff00ffffffffffff00aa00ffffffff00000000cccccccc00000000cccccccc00000000ff00ff00ff00aa00ff000000ff0000000000ffff0000ffff0000ffff0000ffffffffaa00ffffaa00ffff0000ffff0000ff00ff00ff00ff00ff000000ff000000ffffffffff00ff000000000000000000
  | 0, 5 => 0x33333333ffffffffff00ff00ff00aa00ff00ff00ff00aa00ffffffffffff0000ffffffffffff0000ffff000000000000ffff0000000000000000000000000000ffffffffffffffffeeeeeeeeaaaaaaaacccccccc00000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000000000000000f0f0f0f0f0f0f0f0
  | 0, 6 => 0xffffffffffffaaaa0000000000000000ffaaaaaaffaaaaaaff000000ff000000ffffffffffffff000000000000000000aa00aa00aa00aa00ff00ff00ff00ff00ffffffffaaaaaaaa0000000000000000ffffffffaaaaaaaaffffffffaaaaaaaaff00ff0000ff00ffff00ff0000ff00ffffccffccaa88aa88cccccccc88888888
  | 0, 7 => 0xffffffffffffffffffffffff00000000ffffffff00000000cccccccc00000000ffffffffaa00aa00ffffffff0000000000000000000000003333333333333333ffffffffffff0000ffff0000ffff0000ff00ff00ff00aa00ff00aa00ff00aa00f0f0f0f0f000a000f0f0f0f0f000a00033333333333333333333333333333333
  | 0, 8 => 0xffffffffaaaaaaaacccccccc00000000ff00ff00aa00aa00ff00ff00aa00aa00cccccccccccc0000cccccccccccc0000ffff0000ffff0000ffff0000f0f00000cccccccccc008800cccccccccc008800ffffffffffffffffff00aa00ff00aa00ff00aa00ff00aa000000000000000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0
  | 0, 9 => 0xffffaaaaffffaaaaf0f0a0a0f0f0a0a0ccccccccccccccccc0c0c0c0c0c0c0c0f0f0f0f0f0f00000f0f0f0f0f0f0000000ffffff00ffffff00ffffff00ffffffcccccccc88888888cccccccc88888888ffff0000ffff00000000ffff0000ffffc0c0c0c0f0f0c0c0c0c0c0c0f0f0c0c0aaaaaaaaaaaaaaaa0000000000000000
  | 0, 10 => 0xffffffffffff0000ffffffff00000000cccccccc55555555cccccccc55555555ff00ff0000000000ff00ff0000000000ffffffffff00ff00f0f0f0f0f000f000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a00000000000000000ccccccccccccccccffccccccffccccccffccccccffccccccaa00aa00aa00aa00ff00aa00ff00aa00
  | 0, 11 => 0xf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ffffffffffffffffcccccccc88888888ffccffccffccffccccccccccccccccccffffffffaa00aa00cccccccc880088000000ffff0000ffff00ffffff00ffffff00ff55ff00ff55ff00ffffff00fffffff0c0f0c0f0c0f0c0f0c0c0c0f0c0c0c0ff000000ff00aa00ff000000ff00aa00
  | 0, 12 => 0xffffaaaaffffaa00ffffaaaaffffaa00cccccccccccc8888cccccccccccc8888ff00ff00ff00ff00ff00ff00f000f000ffffaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaa333333333333333355ff55ff55ff55ff00ff00ff00ff00ffffffffffffffaaaacccccccccccc888800000000000000000f0f0f0f0f0f0f0f
  | 0, 13 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffff00000000f0f0f0f000000000aaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0f55555555555555555555555555555555ffcceeccffcceeccccccccccccccccccffffeeeeffffaaaacccccccc00000000ffffffffffffffffc0c0c0c0c0c0c0c0ffffaaaaffffaaaa0000000000000000
  | 0, 14 => 0xffffaaaaff00aa00ff00aa00ff00aa00ccccccccffffffffccccccccffffffffffffffffffff0000f0f0f0f0f0f00000ffffffffffffaaaaf0f0f0f0f0f0a0a0ffffff00ffffff00ffff0000ffff0000cccccccccccccccccccccccc00000000ffff00000000ffffffff00000000ffffffffffffffffffffc0c0c0c0f0f0f0f0
  | 0, 15 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00ffffaa00ffffaa00ff00aa00ff00aa00ff00aa00fa00aa00ff00aa00fa00aa00ffffffffff00ff00ffffffffff00ff00ffaaffaaaaaaaaaaff00ff0000000000ff00aa00ff00aa00ff00a000ff00a000ffffffffaaaaaaaaffffffff88888888ffffffffff00aa00ff00aa00ff00aa00
  | 1, 0 => 0xffffffffffffffffffff0000ffff0000ffff0000ffff00000000000000000000ffccccccffccccccf0c0c0c0f0c0c0c0ffffff00ffffaa00ffffff00ffffaa00ff00ff00ff00ff0000ff00ff00ff00ffffcceeccffcceeccffccccccffccccccffffffff000000000000000000000000fffffffff0f0f0f0fffffffff0f0f0f0
  | 1, 1 => 0xf0f0f0f0f000f000f0f0f0f0f000f000ccccccccffffffffc0c0c0c0f0f0f0f0dddddddd55555555cccccccc0000000000ffff0000ffff0000ffff0000ffff00fff0faf0fff0faf0f0f0f0f0f0f0f0f0bbbbbbbbaaaaaaaa3333333300000000ffffffffff00aa00ffffffffff00aa00fffffafafffffafaf0f0f0f0f0f0f0f0
  | 1, 2 => 0xff00ff00ff00aa00ff00ff00ff000000ff00aa0000000000ff00aa0000000000ffffaaaaaaaaaaaaffff000000000000000055ff000055ff000055ff000055ffffffffff0000000000000000ffffffffffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffaaaaaaaac0c0c0c080808080cccccccccc00cc00cccccccccc00cc00
  | 1, 3 => 0xc0c0c0c0f0c0f0c0c0c0c0c0f0c0f0c0fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffffaaaaaaaaffffffff00000000ffffeeeeffffeeeecccccccccccccccc33333333000000003333333300000000ffffffffccccccccccccccccccccccccaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ff0000ffff0000ffff0000ffff0000ff
  | 1, 4 => 0xff00aa00ff00aa00ff008800ff008800ff00ff00aa00aa00ff00ff0000000000ffffffffffffaa00ffffffffffffaa00ffffffff00000000fff0fff000000000ff00ff00ff00ff00f000f000f000f000aaaaaaaaaaaaaaaa8888888800000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00ffffccccffffcccccccccccccccccccc
  | 1, 5 => 0xffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff00000000aaaa0000aaaa0000aaaa0000aaaaff00ff00f000f000ff00ff00f000f000ffffffff00000000fffff0f000000000ffff0000ffff0000f0f00000f0f00000
  | 1, 6 => 0x8888aaaa8888aaaa8888aaaa8888aaaa00ff00ff55ff55ff00ff00ff55ff55ff33333333333300003333333333330000ff00ff00fa00fa00ff00ff00fa00fa00ffaaffaaaaaaaaaaffaaffaaaaaaaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaffffffffaaffaaffffffffffaaffaaff00000000550055000000000055005500
  | 1, 7 => 0xffffffaaffffffaaffffffaaffffffaa55505550555055505550555055505550ccccccccffffccccccccccccffffccccffffffffffffffffffffaaaaffffaaaaccccccccccccccccccccccccffffffffffffc0c0ffffc0c0c0c0c0c0c0c0c0c000000000555555550000000055555555ffffffffffffaaaaffffaaaaffffaaaa
  | 1, 8 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaafffffffffffffffffffff0f0fffff0f0ffffffffffffaaaaffffffffffffaaaaffffccccffffccccf0f0c0c0f0f0c0c0ffffffaaffffaaaaffffffaaffffaaaaffffaaaaffffaaaaeeeeaaaaeeeeaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff0000ffff5555ffff0000ffff5555
  | 1, 9 => 0xaaaaaaaa00000000aaaaaaaaaaaaaaaaaaaaaaaa8888888888888888ffffaaaaffffaaaaffff0000ffff0000aaaaaaaaaaaaaaaaafafafafafafafaf5555555555555555444444444444444400ff00ff00ff00ff00ffffff00ffffffffffaaaaffffaaaaffff8888ffff8888ffffffff00000000ffccffcc00000000
  | 1, 10 => 0xff00aa00ff00aa00ff00aa00ff00aaffff5500ffff5500ffff5500ffff5500aaffaaffaaffaaff00ff00ff00ff00ffff00ff00ff00ff00ff00aa00ff00aa00ffffaaaaffffaaaaffaaaaaaffaaaaaaffccccccff000000ffccccccff000000ff00ff55ff00ff55ff00ff55ff00ff55aaffaaffaaffaaffaaaaaaaaaaaaaaaa
  | 1, 11 => 0xffccffccffccffccf0c0f0c0f0c0f0c0ffccffccff00ff00cccccccc00000000ffffaaaaffffaaaafafaaaaafafaaaaaaa88aa88aa88aa88aa88aa88aa88aa88aaaaaaaaaaaaaaaaaaaaaaaa00000000ff00ff00ff00ff00ff00cc00ff00cc00000000000000000000ff00ff00ff00ffaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
  | 1, 12 => 0xffff0000ffff0000fff00000fff00000ffccaa88ffccaa88ffccaa88ffccaa88ccccccccddddddddccccccccddddddddffffff00ffffff00ff00ff00ff00ff0000005555000055550000555500005555ffeeaaaaffeeaaaaffeeaaaaffeeaaaaaaaaaaaaaaaaaaaaffffffffffffffffffccffccffccffccffccffccffccffcc
  | 1, 13 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa0055005500550055005500550055005500fffffffffffffffffffffffff0f0f0f0aaffaaffaaffaaffaaffaaffaaffaaffffcccccc00000000ffcccccc00000000fffffffff0f0f0f0ccccccccc0c0c0c0f0fff0fff0fff0fff0f0f0f0f0f0f0f0ff00ee00ff00ee00ff00ee00ff00ee00
  | 1, 14 => 0xaaffaaaaaaffaaaaaaffaaaaaaffaaaaffffffffffffaaaaffffffffaaaaaaaaffffffffffffffffffffffffccccccccffffffffffffffffffffccccffffccccffff0000ffff0000cccc0000cccc0000ccccccccffccffccccccccccffccffccffffaaaaff00aa00ffffaaaaff00aa00fffff0f0fffff0f0fffff0f0fffff0f0
  | 1, 15 => 0xff00cc00ff00cc00ff00cc00ff00cc00aaaaaaaaaaaaaaaa0000aaaa0000aaaaffffffffffffaaaaffffffffffff000000333333003333330033333300333333000000000000ffff00000000ffffffff5555555555555555550055005500550055555555550055005555555555005500fffff0f0fffff0f0ccccc0c0ccccc0c0
  | 2, 0 => 0xffffffffaaaaaaaaf0f0f0f0a0a0a0a0ffaaffaaffaaffaaffaaffaaffaaffaa0f0f0f0f0f0f00000f0f0f0f0f0f0000ffccffccffccffccffccccccffccccccfafafafafafafafafafafafafafafafaff00fa00ff00fa00ff00fa00ff00fa00aaaaaaaaaaaaaaaaaaaa0000aaaa000033333333333333333030303030303030
  | 2, 1 => 0xccccccccccffccffccccccccccffccffaaffaaffaaffaaff0000000000000000ffffffff55005500ffffffff55005500cccccfcfcccccfcfcccccfcfcccccfcfffffffffaaaaaaaaeeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaaaaffaaffaaffaafffff0fff0fff0fff0fff0fff0fff0fff0000000000f0f0f0f0f0f0f0f0f0f0f0f
  | 2, 2 => 0xffff0000ffff0000ffffffffccccffff0000cccccccc00000000ffffffffaaaaaaaaffffffffa0a0a0a0ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000f0f0fffff0f0fffff0f0fffff0f0ffffffffaaaa00000000ffffaaaa00000000f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3
  | 2, 3 => 0xffffffffffaaffaaffffffffffaaffaaffffffffffffaaaaffffffff000000000000000000ff00ff00ff00ff00ff00ffccccffffccccffffccccccccccccccccaaaaaaaaaaaaaaaaffaaffaaffaaffaaccffccffccffccffccccccccccccccccf0fff0fff0fff0fff0fff0fff0fff0fffff0faf0fff0faf0fff0faf0fff0faf0
  | 2, 4 => 0xaaaaaaaaaaaaaaaaffffaaaaffffaaaaffffffffaaaaaaaafafafafaaaaaaaaaff00ff00ff000000ff00ff00ff000000cccccccc0000cccccccccccc0000ccccffffff00aaaaaa00ffffff00aaaaaa00fff0fff0fff0fff0ccc0ccc0ccc0ccc0ffffffffff00ff00cccccccccc00cc0000555555005555550055555500555555
  | 2, 5 => 0xffcc0000ffcc0000ffcc0000ffcc0000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffff00ffffff00ff00ff00ff00ff00ffffffffff0000ffff0000ffff0000ffff000000000000555500000000000055550000ffff0000aaaa0000ffff0000aaaa000f000f000f000f0f0f0f0f0f0f0f0fffff0000aaaa0000ffff0000aaaa0000
  | 2, 6 => 0xffffffffaaaaaaaaaaaaaaaa00aa00aa00aa00aaffff0000ffff0000ffff0000ff000000ff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00fffffafafffffafafffffafafffffafaaaaaaaaa0000aaaaaaaaaaaa0000aaaaffffccccffffccccffffccccffffcccc
  | 2, 7 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbaa00aa00aa00aa00aa000000aa000000f0f0f0f0fffffffff0f0f0f0f0f0f0f0aaaaaaffaaaaaaffaaaaaaffaaaaaaffcccccccc88008800cccccccc880088000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffffffffff00000000ffffcccc00000000
  | 2, 8 => 0xff00aa00aa00aa00ff00aa00aa00aa00ffffaaaaffffaaaaffffaaaaaaaaaaaa00003333000033333333333333333333ffffffffaaaaaaaaff00ff00aa00aa0000005500000055000000550000005500f0f0f0f0f0fff0fff0f0f0f0f0fff0ff55555555555555550000000000000000ffffaaaaffffaaaacccc8888cccc8888
  | 2, 9 => 0xaaaaaaaaaaaaaaaa808080808080808000330033003300333333333333333333ffcceeccffcceeccffcceeccffcceeccffffffffffffaaaaffff0000ffff0000ffffaaffffffaaffffffaaffffffaaffffffaaaafafaaaaaffffaaaafafaaaaaffffffff00ff00ff00ff00ff00ff00ffffff0000ffff0000ffcc0000ffcc0000
  | 2, 10 => 0xf0f0f0f0f000f000f0f0f0f0f000f00fffffffffafafafaf0f0f0f0f0f0f0f0ffff5555ffff5555ffff0000ffff0000fffaaaaafffaaaaafffaaaaafffaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000000000003f3f3f3f3f3f3f3fffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaaf
  | 2, 11 => 0xf0f00000f0f0f0f0f0f0f0f0f0fffffaaaaffffaaaaff00aa00ff00aa00f0f0f0f0f0f0fffff0f0f0f0f0f0fffffff0aaa0fff0aaa0fff0aaa0fff0aaa0ffccffccaa88aa88ffccffccaa88aa88ff00ffffff00ff00ff00ffffff00ff00aaaaaaaaaaaaaaaaffffffffaaaaaaaaffff0000ffff0000ffaa0000ffaa0000
  | 2, 12 => 0xff00ff00ff00ff00cc00cc00cc00cc00ffffeeeeffffeeeeffffeeeeffffeeee00000000aaaaaaaa0000000000000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaaffffaaaaaaaaaaaaffffaaaa33333333330033003333333333003300ffffffffffffffff00ff00ff00ff00ffffffffffffaaaaaaffffffffffaaaaaa
  | 2, 13 => 0xffffffffffffffffffffffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaffffffffff00ff00ff00ff00ff00ff00cccccccccccc0000cccccccc00000000ffffaaaaffaaaaaaffffaaaaffaaaaaaffffaa00aa00aa00ffffaa00aa00aa00ffffffffccccccccffffffffcccccccccccccccccfcfcfcfcccccccccfcfcfcf
  | 2, 14 => 0x55ff55ff0000000055ff55ffffffaaaaffffaaaaffffaaaa00000000ffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffffff00000000000055445544554455445544554455445544ffff0000f0f00000ffff0000f0f0000055555555555555555050505050505050000000ff000000ff000000ff000000ff
  | 2, 15 => 0xfff0fff0aaa0aaa0fff0fff0aaa0aaa0ff00ff00ff00ff00ff00ffffff00ffffffff0000ffffaaaaffff0000ffffaaaa00000000ffffaaaa00000000ffffaaaaffffffff0000aaaaffffffff0000aaaaff00ff00ff00ff00ff00f000ff00f000cccccccccccccccccfcfcfcfcfcfcfcf00ff00ff00ff00ff0000000000000000
  | 3, 0 => 0x5555555555550000555555555555ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0ffffffff00005555ffffffff00005555f0f0fffff0f0fffff0f0f0f0f0f0f0f0ffc0c0c0ffc0c0c0ffc0c0c0ffc0c0c0ffffff00ffffff000000000000000000ccccccccffffffffccccccccccccccccffffffffffffffffffccccccffcccccc
  | 3, 1 => 0xff000000ff00ff00ff00ff00ffff00f000ff00f000ff00f000ff00f00055555555555555555555555500000000ffff00ffffff0000ffff00ffffff000000550055555555550055005555555555ffffffffaaaaaaaaffff0000aaaa0000ffffffffff00ff00ffffffff00000000000000005555555500000000ffffffff
  | 3, 2 => 0xff00ff00ff00ff00ff00ff00ff000000ffffffffeeeeeeeeccccccccccccccccffffffff55555555ffffffff000000003333333322222222333333332222222200005555000055550000ffff0000ffff00ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffaabbaabbaabbaabbaabbaabbaabbaabb
  | 3, 3 => 0xff00ff0000000000ff00ffffff0000ffff0000ffff000000000000ffffffffffff0000cccccccccccc0000aaaaaaaaaaaaaaaaaaaaaaaaffffffffaa00aaaaaa00aaaaaa00aaaaaa00aaaaffffffffffffff00ffffffffffffff0033333333333333333333333300000000ffffffffffffffff3333333300000000
  | 3, 4 => 0xffaaffaaffaaaaaaffaaffaaffaaaaaacccccccc88888888cccccccc00000000ffc0ffc0ffc0ffc0c0c0c0c0c0c0c0c0cccccccc00cc00cccccccccc00cc00ccccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0ffffaaaaffffaaaaffffa0a0ffffa0a0aa00aa00aa00aa00000000000000000000000000000000000000ffff0000ffff
  | 3, 5 => 0x55555555555555555555000055550000fffffffffffffffffff0fff0fff0fff055555500555555005555550055555500aaaaaaaaaaffaaffaaaaaaaaaaffaaff000000000f0f0f0f000000000f0f0f0fcccfcccfcccfcccfcccfcccfcccfcccfffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000
  | 3, 6 => 0x3333000033330000333300003333aaaaffffaaaaffffaaaaffffaaaaffffffaa0000ffaa0000ffaa0000ffaa0000f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffffffffffffffccffccffccffcc000000000000ffff000000000000ffff
  | 3, 7 => 0xfffffffffffffffffcfcfcfcfcfcfcfcffffffffffffffffeeeeeeeeeeeeeeee0000000000000000ffffffff00000000ffffffffff000000ffffffffff0000000000000000000000ff00ff00ff00ff00000f000f000f000f000f000f000f000fffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeee
  | 3, 8 => 0xffff0000ff000000ffff0000ff000000ffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffee00000000ffff000000000000ffff0000fff0fff0f0f0f0f0fff0fff0f0f0f0f000000f0f00000f0f00000f0f00000f0f0000000000000000ffff0000ffff0000ff00ff00ff00ff00ff00ff0000000000
  | 3, 9 => 0xccffccffccffccffccffccffccffccffccccffffccccffffccccffffccccffffffffffffffffffffff00ff0000000000ffffffffffffffffffffffffff00ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffffafafafafafafafaffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0
  | 3, 10 => 0xfffffff0fffffff0fffffff0fffffff0fff00000fff00000fff00000fff0000000550055005500550055005500550055fffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaa0033003300330033003300330033003300000000ffffffff0000000000000000ffffffffffffccccffffffffffffcccc
  | 3, 11 => 0xffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fffafffafffafffafffafffafffafffafffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00ffffff00ff00ff00ffffff00ff00ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x80a0483016a0405024280b505024281305a8101a02008494080a0184416a040803c1c0b50201c1a0c05a810140902821408070301402a040180802005
  | 6, 0, 0 => 0x9814090100416c000201c1a021282d8000405090040105b000081701070460b60001014030280416c000208842020082d8000a0b814101809b00008100100430206000103e100103816c0005008021e0982d8000405008021d05b000080a0b870360b60006808100100416c00020641a0c0c02d800040505c041605b000080a048142a0b6
  | 6, 0, 1 => 0x10140d0603816c000202868010d82d800040505c040819b0101417030144a187000c8080a0b83016c00050c404010c02d800040505c043005b000080a0b814302f600010142e0100416c00020280c05008398002d16024040105b000140901004260b6000ac080a0b80854c000201c1a021482d8000405024500105b00014140c09c260b6
  | 6, 0, 2 => 0x282e020e04c16c000202812400082d8003f0505c0a3e0c30007a0a06808020b6000101409010f016c0002040040e1c02d8002b0505c281809b000080a010044e37600010142e0280416c00020ec74020082d8000405024720105b000083401004460b6000101417010e06ec00020646c020082d8000a04814021305b000080d0100430356
  | 6, 0, 3 => 0x102e020086094c00020282e05040398340405034042905b800141724860260b6000b408030100416c00020282e0504121800040505c044705b000084608008020b6000100e210100416c00020285c022282d8002b02028120214b00008440b8a4300b60001014090110c16c00158101409010958002b0202868021c3000080a2100802416
  | 6, 0, 4 => 0x101409010f816c00020288c530082d8002b020281202293000080a0a0604e0b60001012100100416c000201ca20d0102d8000a1a008021305b000080a28008020b60001042020086000c00020282e4f2702d800040505c9a011bb000080a010043c0b6000100e020093016c00020285c02008dd8000403834021b05b000080a0b80896376
  | 6, 0, 5 => 0x1014212c86016c000204004290702d8000a2c008021305b0000810010941c0b60001014090280416c000202806021c02d800040505c04291bb000080a0b8084a37600010140c0c09c16c000202812020082d8000405014021e05b000ae0a04808020b60001014170115816c000202404381182d8000a2a950021805b0000807068082a0b6
  | 6, 0, 6 => 0xac080a048082ac0019010141702821800040505c045e19b000080a048088a0b60001c1a020084c16c001581012020088d800040505c041c05b000080a04808ba0b6000ac080a1a00852c00020282e022e02d80004010041c5b05b000080a01004b40b6000ac080a1a0084ac001581014090086d8002b020282e140c30000817010a8460b6
  | 6, 0, 7 => 0x101417011986ec0002028ca4e0c02d800640505c281305b000080a0b808c60b60001014020098816c00020881a020082d8002b02028060200b0002e140c08c260b60001014170118416c00020282e050e02d800040502404011bb000080a17008700b600010141704060c0c00020282e5f008dd8000a04808701305b00056040505c18186
  | 6, 0, 8 => 0x102e020088c6ec0002040020e0d82d800040500c042505b000560a048080213600010141702820d8c000202812013002d8000405024046b05b000080a0b80436376000ac080a048a002c00020282e023502d800040505c04693430001417010a8260b600010ce0d0100416c000202404291182d80004048084a2305b000080a048149c0b6
  | 6, 0, 9 => 0x101405040604ec00021cc12020082d8000405024047205b000140901094260b6001c42e020086016c000505ce0180982d8000405008701e05b00056041a008022360001014093780416c0005194dc010c02d8002b0202868010db000080a17134020b6000101417009b416c0015810142e0100580004050b8044b05b000080a01808520b6
  | 6, 0, 10 => 0x1014780100416c00168b02e02008dd80004051dc040105b000141701004263760001012010d88c16c00020282e4f1482d800040b850302305b000080706814020b60002812023b04c16c000202874020082d8002c0b9d4021805b000080a17008520b6000101409010e016c00020285c021282d8000a04808521305b000080a0b9d0020b6
  | 6, 0, 11 => 0x10fc100100416c0002028fa020082d800040500c021b05b000560a1a0080213600010c80a0b83016c003e028f6020082d80004051e80a0105b00056040514004016000102e0c0c08c16c000202404151182d8002b0202804010f3000200200838260b6000101409028e016c000202812150d82d80004320282e1405b000f20a0b8087c0b6
  | 6, 0, 12 => 0x10142e0119816c000202804250f02d8000a0b8501c1305b00014170a04c164860001014030105416c0002028fc020082d8008002028122905b000080a04934020b6000101417028a816c0002028041c1382d800570b81804010c3000081001004fe0b6000ac080a0480802c000202812022582d8000401808022305b000080a1717c020b6
  | 6, 0, 13 => 0x101409010a416c000202812021282d80004050d0043805b000080a04a20020b6000110e09010050cc00020282e850c02d8000901004461305b000080a17004360b6000100e100100416c00022101a020082d8000a04804361305b000080a0100430836000ac080a0481402c000202904030102d8000405008521e05b0007e0a0480802816
  | 6, 0, 14 => 0x1014651486016c00021102e4e0c02d8000a01808021305b000141747060260b60001014170123416c000202812051282d8000401004308c05b000080a04808ec0b60001014094580416c00020285c020a82d8002b020282e020e3000080a0b809140b6000105c020088c16c0044828aa020082d8000a0b830301305b000140901054260b6
  | 6, 0, 15 => 0x1014094780416c000203404014a02d8000a0b808021849b000080706808700b60001014920b83016c0002028125f0082d800040505c049105b000082204808020b60001014090114816c000202812020402d8000405024049005b000080a2323c020b6000100e060100416c0015810140200989800041d824040105b000080a04814520b6
  | 6, 1, 0 => 0x1014090126c16c000202812024d02d80004010043c2305b000080a0b814109960001130020086016c00020282e02228dd800040525c040105b000881737004300b6000b4582e0100416c000202812023302d8000a17008021305b000081901808020b60001014010d87816c00448292c020082d800040b8401e1805b0005a950b808020b6
  | 6, 1, 1 => 0x1014170282144c0002028a2090102d800040800802a105b000080901004460b60001014090128016c000505d3e180982d80004050d0042905b000080a04a78020b6000101409011a416c000202868021282d8000405024021b05b0013a0a0b8087c0b600010c80a0b81410c000202804150f02d8000405024049c05b00008170282030236
  | 6, 1, 2 => 0x80a0ba38300b60001014aa1483816c00158101409010e18000404814022305b001521754004300b60001014a70105416c0002028042a1382d8002b0201c1a0200b000f80a53008020b600294080d0100416c000529146010c02d8000405024041505b00014170a1b0260b6
  | 7, 0, 0 => 0x101417011a41648700010141701005600b70001014094b008020b700010140d010941c0b70001014af0086036ae70002804290c09c260b7000c808870b8080286700010141701039360b7000101402390604e0b7000101402070e04e0b7000115a0200861580b7000c82e020088c260b7000102e020a9b0460b70002804250c09c260b7000ac080a0b80430607000102e010d88d560b7
  | 7, 0, 1 => 0x1014170109416687000c8080a5a008020b70002804760c09c260b7000115e020086046ae70001014b3010044e0b700274080a0b808700b70001014171f060360b7000101417011a41c0b7000102e0200ac8460b700224080a04808020b7000102e1000860360b7000282e02009fc260b700010140902804300b7002c4080a0b808020b700010140d010a41c0b7000c8141701054260b7
  | 7, 0, 2 => 0x15c141700860360b7000101417010a41668700068080a0b8084a0b7000101417012ec300b700010320a04808020b7000101417012e8300b700010c80a5780802ae70001014510b808164870001014170086d720b7001f0080a23008020b700011703b0b808020b7000102e0200adc460b7000101417010056c0b7000101417010616a0b7000b53a0a0b808020b7000102e020a88d560b7
  | 7, 0, 3 => 0x1002180d89c460b7020282e0d010f8300b8000102e021f060460b700068080a0b808520b700010141723008700b7000ac08170114830237000c8080a0b8144a0b70001014510b8081c0b7000100e870b808020b700200080a0b8a4d80b700011800a0b808020b700274080a010044e0b7000117e0a04808020b7000101417010057c0b7000282e025e860260b700011780a04808020b7
  | 7, 0, 4 => 0xad8a040505c0401700314080a0b808960b7000102e020088d720b700010c80a0086c4e0b7000282e020c0f0260b7000102e1001054300b700010c80a0b8087c0b7000ac08640505c0452700010140901054020b7000c8080a0b814520b700010141762004300b700011860a0b808020b700010c81708008020b7000101417013082a0b7000ac08c10505c04017000687e0a0b808020b7
  | 7, 0, 5 => 0x15cc80a0b808020b700010141712860c00b700010141701070300b700314080a0b934020b7000118c1754004300b70001014510b808300b70001014090100416ae700010c817010e0460b700010141702861360b7000102e0200860460b70001014050c0e04e0b70001014150c06c4e0b700000140901004260b600314080a17008020b7000101446010044e0b70015c2e0200860460b7
  | 7, 0, 6 => 0x80a17008020b6000282e013606c260b7000ac141701094301370001c141701004260b700010c8020089c460b700010140200861940b7000ac0864050240401700011920a0b8082a0b700029901701054300b700010141714860c00b7000100e1706808020b7000ac080a0b80870487000102e050088c16487000282e4000860260b700010141701055720b7000282e0200b1c260b7
  | 7, 0, 7 => 0x1e4080a0b8082a0b7000ac080a010044e48700010320d00860360b700010141700b30c00b7000282e020084c1633700029241701004260b7000ac1417010a43013700010141701055960b7000ac080a0b808e4187000ac080a0b8081c387001f0080a04808020b70001004150c09c460b7000101417029a4300b7000102e0500838460b7000295e0200838260b7000c8080a0b808100b7
  | 7, 0, 8 => 0x10c80a6a008020b700011a61708008020b70001014510b814300b7000102e0500860460b7000c8080a0b97c020b70005c04013608c260b70001014d20b808300b700010c80a68808020b700010140200b404e0b7000282e010d84d9e0b7000ac080a010041c277000282e0200b38260b7000b408cd0b808020b700010141704808700b700010320200860980b700010c80a010544e0b7
  | 7, 0, 9 => 0x10140200b6c4e0b70001014da01004300b700010140200839b20b7000102e0200b60460b70001014aa010041c0b700010c80a01005ae0b7000101417540a4300b7000282e020a9b0260b700010325106808300b700010c80a0b814020b700011ac0a0b808020b7000ac1417011d83013700010140200b544e0b7000c8080a04808020b7000ac080a5985c04017000101409010044e0b7
  | 7, 0, 10 => 0x314080a0b8084a0b700200080a148604e0b700010144d008604e0b70001014d30b808020b70001014172e860360b700010320d01054300b7000ad3a040505c04017000c8080a0ba3c020b700010141701378300b70005c04011184d9e0b700010326406808020b7000ac080a01004302770001014176e808020b700010140200b704e0b7000101402258604e0b70001014173d808020b7
  | 7, 0, 11 => 0x10141701054380b700010141723008960b7001f0145547804300b7000ac08640505c021b70001014e20b808020b7002001417010f8300b700314080a0b808520b70001014210100416487000101417011d8d80b70038456040505c021b70001014090100416687000282e020a84d9e0b70005c040111aac260b7000ac081700860362370001014e004808020b70001014176f804300b7
  | 7, 0, 12 => 0x1014e60b808020b7000101417028a4d80b7000fc1402008604e817000c8080a010e04e0b7000b45817010041648700010141701395720b70001014e401060700b700010c80a048084a0b7000102e022e860460b7000101421010041c0b700010141702894d80b7000101417010e1c60b7000ac080a0b81430387000ac080a0b854301b7000295e020086026ae7000ac080a0b91804017
  | 7, 0, 13 => 0x10c80a74008020b7000ac14170114830137000ac08640b808022370001014021289c164870001014020089dc60b7000b45817010041c0b7000ac080a02804302770001014176e814020b70005c200200860260b700011ce1701004300b70038456040b8080223700010c80a04808520b700010141701394300b700010c80a0b808ba0b7000102e0222860460b7000102e060100430867
  | 7, 0, 14 => 0x101402128384e0b700011e00a04808020b7000102e0200bbc460b7000101417013b8700b70001014021489c16487003b4080a0b8a4300b7000101417013b0700b700010142101004300b700010141701338780b702029d61706808300b8000ac081701054302370002802180d89c260b700010c80a0b8088a0b7000101417013a8300b70001014e9008604e0b7000102e0200a84460b7
  | 7, 0, 15 => 0x1901417010e0260b700011e817013cc300b700010140200861b2ae700010140200838980b7000101402148384e0b7000c8080a0ba78020b700010140d00838360b7000101417013c8300b7000ac08640505c04157000c8080a0b808d20b7000110e170106070867000282e020084d720b700011e20a0b808020b70015c2e0d01004300b70005c04181c08c260b7000b4080a17008020b7
  | 7, 1, 0 => 0x274080a0b8084a0b7000101417013e0300b7000c8081701004460b7003d8080a0b808020b7000ac080a0b82404017001f0145500860360b7000282e050084c1648700010141701005ee0b7000110e02008604e867003d8ae0a0b808020b70000802181388c260b7000c8080a0b809400b700010140200bb84e0b700010140200bb04e0b700010141701020d80b7003d41417010f8300b7
  | 7, 1, 1 => 0x274080a0b808520b700010141701005f40b7000ac080a0b8089618700010141701005f20b700010c80a0b80802377000101451068081c0b70002804150c09c260b7000282e0500838260b7000c8080a0b808380b700011ce1702804300b7000101a0200838460b70001014170086c16687000c8080a2885c040b7000119a0a0b808700b7000100e0a57808020b70019014020089c260b7
  | 7, 1, 2 => 0x1f0aa0200860460b70001014e07f808300b700000080a010043c0b6000ad00040505c52187000102e020088dfc0b7000119a0a010044e0b7000ac080a0b9340218700010140d010541c0b700010141702939320b7003f4080a0b808020b700010141701061f80b700010142102804300b7000c8080a0b8082a0b7000282e0200861f60b7000119a0a01808020b700068080a0b804360b7
  | 7, 1, 3 => 0x1f0145501054300b700010140500bb04e0b70001014023b0604e0b700010141723008520b700010150201004300b700000080a0b81410186000101417010f016487001f0c80a2a808020b7000b4581702804300b7000102e0200c04460b7000102e0527060460b7000282e0500860260b7000102e020088c1668700010141702862000b7000101417230084a0b700010141751938300b7
  | 7, 1, 4 => 0x314080a04808020b7000c8081702804460b7000282e0200b60260b700010c81701094460b70001014170141c020b7000101417012f4300b700010150623008020b7000101405128604e0b700010141701038780b700010c80a0b8149c0b7000101417008620a0b700010150410808300b700314080a0b97c020b7000641a0200860260b700068081701004460b700010140981808020b7
  | 7, 1, 5 => 0x10141701060780b7000ac6404050080227700010141701006140b7000c8080a0112c4e0b700010150951804300b7000c8080a0b8142a0b7000ac1417008603613700010141700a64c00b700010141700862100b7000107602008604e0b7000ac080a0b8084a487000ac080a0b80802e3700010c817010a4460b700068080a0b8082a0b7000101405148604e0b7000ac64040505c04387
  | 7, 1, 6 => 0x10141701430300b7000282e022e860260b7000101417048084a0b700314080a0b808cc0b7000ac08640505c50017000ac080a0b808520e7000101402480604e0b7000102e010c180460b7000115e10010041c0b7000101417011b1360b700000080a04808020b6000101402360e04e0b7000ac080a0b8084a0e7000ac08171400430237000ac080a0b808524870001014170142c2a0b7
  | 7, 1, 7 => 0x12220a04808020b700010141788004300b700384560a0b80802137000101402290604e0b70001014170143c300b700010141702c1c020b7000101417010f99c0b70001014170a860c00b700010141704808520b70001014020089c170e7000ac2e020086046137000101402040604e0b7000ac080a0b80802ee700010c80a0b804c00b700434080a0b808020b7000ac080a0b80802ec7
  | 7, 1, 8 => 0x10151b0b808020b7000ac141701054301370001014920b808020b700010140901060700b70001014028d0604e0b700010150604808020b7000101519148604e0b700010151804808020b7000102e02008622e0b7000282e0200a84260b7000acc80a0b8080213700010141701458300b700454080a0b814020b7004502e0200862260b7000101417011a4d80b7000101417890a4300b7
  | 7, 1, 9 => 0xc8080a10808020b700010141701006400b700314080a0b804360b70001014510b808d80b700000080a04814020b6000c8080a0b8a0020b7000ac08cd0505c0401700010141702860780b700010881701004300b70047c080a23008020b700478080a0b808020b700011820a0b804360b7000101402008623a0b7000c8080a0b809ca0b7000282e0200bbc260b7000102e028e060460b7
  | 7, 1, 10 => 0x115e100100430ae700010c80a04804360b7000102e020088d9e0b700010141701095c60b7000281a0200838260b7000ac080a0b8144a187000100e0a0b814020b700012460a0b808020b700011821701004460b70001014020ab384e0b7000102e6f00860460b700010141701488300b700010141701484300b700010148f008604e0b7000ac080a0b808ec1870001014090100416417
  | 7, 1, 11 => 0x10141793014020b7000101417010f8164870001014e4010a4300b700010142101006020b7000101409010043c0b700011820a0b8082a0b7000102e100100416487000101525010041c0b7000101417010a5c60b70001014920b814020b7000c8080a010944e0b7000ac080a0b8145218700314081701004460b700010c80a0b9bc020b70001014e401094300b7000102e0292060460b7
  | 7, 1, 12 => 0x282e0527060260b7000ac080a0b808d8387000102e021c08c16487000282e020084c16687000101417010f81c0b7000102e05009b0460b700010c9280b808020b7002c4080a010044e0b7000ac09270505c04017000102e10010041c0b700314080a0b8082a0b7000ac64040505c044b700010881702804300b7000c8080a010a44e0b700010329206808020b70001014010d89c16487
  | 7, 1, 13 => 0x102e02070e0460b7000ac080a0b8092018700068141701004260b700000080a0b808380b6000110e170109430867000102e020088e540b7000c8080a0b808bc0b70005c04250c08c260b70001014020c26c4e0b70001014024d0604e0b700010141701095dc0b700010c80901004460b70001014010706c4e0b700010141700862520b700010141701095d80b7000282e0200c04260b7
  | 7, 1, 14 => 0x10c80a048082a0b7000ac080a01004d8277000c8141702804260b7000282e760c06c260b7000110e17010a4308670001004011388c16487000ac080a0b8081018700190141701094260b70001014174f060700b70005c04290c08c260b70001014b30b804360b700010141701308020b7000101417010a5dc0b7000b4080a04808020b7000101417010a5d80b7000102e0239060460b7
  | 7, 1, 15 => 0x102e0200862580b7000102e050088d560b700010141701005720b700010141701006560b7000119a0a0b8084a0b70001014020a89c1648700010149e008604e0b7001f0145501004fe0b700274080a0b804360b7000101402348604e0b70001004010709c460b7000ac080a0b8d004017001901417010a4260b700010c8730b808020b700010c80a0b808e40b7000102e1001004300b7
  | 7, 2, 0 => 0x10141723004360b700010141701005960b7001901417011d8260b70001004010c09c460b7000ac080a0480802187000282e010c180260b7000119a0a0b808520b70001014020a8384e0b70005c04760c08c260b700384080a0b808700b7000101402500604e0b700011661701004460b700010140200a644e0b7000b4082101004300b7000ac1417140043013700010140d01004fe0b7
  | 7, 2, 1 => 0x6814172a808020b70001014020a8604e0b7000102e1002804300b700010320d0100416487000ac080a0ba3c0218700010c80a010044e0b7000102e0200cc4460b700012612f0b808300b700010140200cb84e0b74e810141706808020b800384080a010044e0b700274081701004460b70001014b30b8082a0b7000101402008625a0b7000101451010604e0b7000c8080a0b808780b7
  | 7, 2, 2 => 0x102e050c0e0460b7000102e150c06c460b70001014020089e6c0b7000ac64040505c04257000102e4601004460b7000126a1701004300b70001014d101004300b700010320d010041c0b700010c8170086c460b700010142101004d80b700012680200862660b700274080a0b8082a0b7000c8080a0b900020b7000101417028f8300b700012640a04808020b700010141702a64700b7
  | 7, 2, 3 => 0x10140200861ae0b7000101417230082a0b7000102e0200862740b700224080a0b808020b700010c80a0b814700b700010141701006720b700010c80a0b854360b7000ac64040505c04297000b4581701004d80b70001014ff010041c0b7000ac080a0b80436487004e0141701054300b700010140500a644e0b70001014d401004300b700010141702805720b7000282e02008626e817
  | 7, 2, 4 => 0x10c80a028044e0b7000100e0a06808020b70001014950b808020b700010141753008020b700010141701006780b700000080a1a008020b6000ac080a04808020b7000101402129b04e0b7000ac080a0b808309b7000110e0a0b8080268700010320d01004300b7000ac080a0106070277000ac080a0b8041c1b7000100a010c09c460b700010140901005c60b700068080a0b80a760b7
  | 7, 2, 5 => 0x282e0200aac260b7000ac080a0b808d2187000ac0817010041c23700010141701056800b700010141701004380b7000101417010567e0b7003145a2c0b808020b700314141701004260b700010c81701054460b7000101421010067c0b70001015040b808300b70001014050a8604e0b7000ac08170100446487000282f3d00860260b7000101402149b04e0b700010141704804360b7
  | 7, 2, 6 => 0x102e0225860460b700010320d02804300b700010141701006860b7000102e0200b6c460b7000282e02070e0260b700068080a57808020b7000102e1001005de0b7000101409010a4300b7000101417a1004300b700190140901004260b7000282e021c04c16487000282e05009b0260b7000102e0901004460b700010140901094300b7000101417010e01741700011080a0b808020b7
  | 7, 2, 7 => 0x102e4d00860460b7000ac08640505c04017000282e050084d9e0b700010c80a0b808960b700010142101060700b7000c8080a5780802ae7000128c0a0b808020b70002804011384c16487000101417010628a0b7000101417a2008020b7000101417048082a0b7000ac080a2885c041870001014020089c174170001014e801004300b7000ac08170100430237000102e0200b70460b7
  | 7, 2, 8 => 0x1014e400860360b7000101402760e04e0b7000c8081708008020b7000101417011b0780b700010140200862920b70001014170086dc60b70020008640505c520b700012901701054300b700010c80a0b934020b7000101428008604e0b700011700a0b808020b7000101417a3808020b70002804010709c260b7000fc1417008603681700010c80a17008020b700200081714860460b7
  | 7, 2, 9 => 0xc8ae0a0b808020b700274141701004260b700010141701808020b7000b45802008604e0b7000fc2e020086046817000c80817010e0460b70002804010c09c260b7000101417011a69e0b7000101417010629c0b700010154d04808020b700012980a0b808020b700012960a0b808020b7001f014550100416487000c8080a0086c4e0b700012940a0b808020b7000ac64040505c04527
  | 7, 2, 10 => 0xc808020089c460b7000126017013cc300b7000101417029381c0b7000110e1700860368670005c02180d88c260b700011c80200860460b700010140200bdc4e0b700010141700bb8360b7000fcc80a0b80802817000ac080a0b8084a6c700010141700bb0360b7000102e021288c16487000102e020088dc60b7000ac08170280430237001f01455010041c0b70001014170293816487
  | 7, 2, 11 => 0x10320d01005420b7000282e4601004260b70001015540b808020b700010140200d4c4e0b70001014174f094300b700010141701055c60b70019014170086c260b7000101417550a4300b700010c80a72008020b700010141701062a40b7000102e0212838460b700012a21701004300b7000ac080a0b808526c7000102e021488c16487000ac08640505c0a01700010141701006a00b7
  | 7, 2, 12 => 0xc8080a0b94c020b7000119a0a0b804360b7000aeb2040505c04017000101402009fc4e0b700012b01701004300b700010141700862ae0b7000102e0200bb8460b7000102e0200bb0460b70001014174f0a4300b7000c8080a010544e0b7000c8080a0bd58020b700012aa0a0b808020b7000fc080a04808020b7000282e050c0e0260b7000102e0214838460b7000282e150c06c260b7
  | 7, 2, 13 => 0x1014173b060360b700011780a0b808026870005c04150c08c260b7000fc080a0b808d218700010155c0b808020b700010c80a0ba20020b700010141701055dc0b700010c8870b8080286700010141701055d80b700384080a0b8084a0b700000080706808020b6001902e020088c260b70001014170098016487000280a010c09c260b700010155b0b808020b700012b40200860460b7
  | 7, 2, 14 => 0x1014170131c700b700010141702895320b7001f0145502804300b7000ac1417010041c13700000080a04808700b6000101417af008020b7000119a1701004460b7000c8081906808020b700190141701054260b7000ac14170100426487000101417ae804300b7000103e1708008300b700010140d028041c0b700010141700838c00b700384080a0b808520b7000c8080a0b814020b7
  | 7, 2, 15 => 0x101417518a4300b7000102e0512860460b70001014020083ac20b700580080a0b808020b7000ac64040505c021b7000101417028a5320b700010141f0b808300b7000282e0901004260b700010141700862be0b70001014020c0f04e0b700010141720060700b700010141700860c00b7000119a0a0b8082a0b7000ac080a108080218700010761700860360b7000102e023b060460b7
  | 7, 3, 0 => 0x10c80a0b8144a0b7000ac080a01005d8277000102e0514860460b7000101440008604e0b700010141701062c40b7000ac5a2c0b8080218700010140200b1c4e0b7000ac14170100430137000282e0200b70260b70001014af01038700b7000282e0200b6c260b700068080a0b814020b700010141701005280b7020282e0d02894300b8000100e0a0b808700b700010c80a0b808ec0b7
  | 7, 3, 1 => 0x282e0200d8c260b7000ac64040b80802237000c808170112c460b700010c80a0b814520b70001014013606c4e0b7000ac080a0109430277000100e0a010044e0b70001014170301402187000b4581726804300b7000c8080a0b808ba0b7000282e4d00860260b7000101417010f8d80b700010141717008020b7000102e1001004d80b7000101417010e0163370001014920b808700b7
  | 7, 3, 2 => 0x1004013609c460b7000101417014fc780b7000102e0204060460b7000ac64040505c0415700010140200b384e0b700010c80a010043c0b7000102e0248060460b7000282e020084c176570001014020089c1633700010321001004300b7000101492010044e0b7000ac080a010a430277000102e02360e0460b700010c83b0b808020b700010140901590020b700012680200838460b7
  | 7, 3, 3 => 0x29c80200860260b70001014e00159c300b700000080a0b808540b6000282e021284c1648700010141706830300b7000282e0200b8c260b700011c80d01004300b700010c80a0b808100b7000ac14170280430137000101417010941741700010140900860360b700012cc0a04808020b7000102e0229060460b7000fc080a0b8142a18700010142c04808020b700010c80a0b809200b7
  | 7, 3, 4 => 0x11e01754004300b7000c8080a0b808023770001014170ab38360b7000282e0212838260b7000102e021c08d560b700314080a0b808020b7000282e021484c1648700010140d01005420b7000c814020089c260b700012d60a0b808020b700012d40a0b808020b7000101417010a41741700010c80a0b808a40b70001014020a9b04e0b7005a4080a04808020b7000101417015a0300b7
  | 7, 3, 5 => 0x2a4141702804300b7000101421010a4300b7001f0081001004300b70001004011388d560b7000282e0200bb8260b7000282e0200bb0260b7000102e0200db8460b700010c80a0b97c020b70001014af0106070ae700010120200860460b700010156d00860360b700010142101094300b7000282e0214838260b70001014af23008020b7000110e2101004308670015c1417015b0300b7
  | 7, 3, 6 => 0x1014174d060360b7000102e1001060700b700010141701021440b700010140212bb04e0b7000005604050240401600010320d01004d80b7000102e020ab38460b7000282e023b04c1648700010140901054300b700010141701006540b7000102e8f00860460b7000ac080a0b808303c7000101a0200862e00b7005bc080a0b8080233700010c80a04808020b70021c2e020086026867
  | 7, 3, 7 => 0x102002008604e0b7000101417010e1720b700314080a0b814020b700010c80ab6808020b7000b6e81701004300b7000c8081701094460b700294080a0b808020b700010140214bb04e0b7000282e023b038260b7000c8080a0b8149c0b700010141701006e60b700011820a0b814020b700010c80a0ba3c020b700012da0200860460b70001015720b8a4300b700010141701006e20b7
  | 7, 3, 8 => 0x102e024d060460b7000102e010706c460b7000ac080a4905c040170001014170112c1633700010141701006ee0b700012ec0a0b808020b700010c80a0b808cc0b700010140901006ea0b7000c80817010a4460b70001014021f0604e0b7000ac080a0b804d81b7000ac08070505c04017000ac080a0114830277000102e010d88c164870015c141701060700b700334141701004260b7
  | 7, 3, 9 => 0x282e0512860260b700010157a01004300b700010c80a0b809340b700010c80a04814020b7000101417015e4300b70015c1402008604e0b7000101417028e0164870001014170a86c16487000101410010041c0b700010141727060c00b70001014af04808020b70001014020089d720b700010140200862c3787000102e020c26c460b70001004181c09c460b7000ac080a8d85c04017
  | 7, 3, 10 => 0x10157f0b808020b7000282e0514860260b7000c8080a0b804c00b700010157e01004300b70000014170a060260b600010141702838700b7000ac081701004d82370001014170a838360b7005f4141701004260b7000ac64040505c50017000282e020084ef80b700010c80a0b809360b700068080a06808020b7005ec081701004460b700010141750060360b700010c80a010e04e0b7
  | 7, 3, 11 => 0x101405008384e0b7000b4080d010041c0b70001015830b808300b7000101a02008601782700010141700cb8360b7000102e020a88c16487000102e9e00860460b700384080a0b804360b7020282e0d011a4300b80001014510b860360b7000102e0234860460b700010c80a0b809380b7000282e02c0860260b70001015800b808300b70001014050089c1648700010141702806e20b7
  | 7, 3, 12 => 0x1014090100416867000102f8400860460b70001014b30b814020b70001014171b008020b7000101417010043c0b70001014510b830300b700012600a04808020b7000102e020a838460b700010c80a0ba78020b700010141723008020b7000282e02360e0260b7000102e0250060460b7000102e0200a64460b700010c80a0b808d20b70001014170113c020b7000ac640a0b80802137
  | 7, 3, 13 => 0x10157a02804300b7000101405008604e0b7000102e0200cb8460b70002804013609c260b700384081701004460b700010141702de4300b7000282e0204060260b7000ac08170100446ab700010a21701060460b700000080a048084a0b600010141754138300b700010320d01060700b7000282e053b060260b700010c80a0b809400b700614080a0b808020b700314080a0b8088a0b7
  | 7, 3, 14 => 0x10140200b604e0b7000101417200a4300b7000100e0a0b8084a0b7000101417010a58e0b7000101417010070e0b7001f13a0a0b808020b700010141701006800b7000102e020a860460b700010141720094300b700274080a0b814020b7000101417010067e0b700010c80a2885c040b700000080a04808520b600010141720618300b7000101417010958e0b700010c81701004460b7
  | 7, 3, 15 => 0xac080a0b8087c1870001014af010a41c0b7001f0145501004d80b700010141723014020b7000101417010941633700200080a0b8a416487000102e0500a64460b70001014920b8084a0b7000ac08170800802187000100e0a0b808520b70001014170293c020b70002804011384d9e0b70001014af010941c0b700010c80a0b8082a0b7168102e0d010a4300b800010141701007100b7
  | 7, 4, 0 => 0x1014170112d720b7000102e02129b0460b700010158a0b808020b700010141701005aa0b7000ac0817010607023700010141702938d80b700200080a0b8a41c0b700010141704808020b7000101417010a416337000101406010041c0b70001014920b808520b7000cb120a0b808020b7000ac080a00860362770001032cd0b808020b700314080a0b8080237700028120200860260b7
  | 7, 4, 1 => 0x12901701004300b7003b4080a0b938300b7000102e050a860460b700000080a0b8080237600010142e01004300b7000102e02149b0460b70001014022e8604e0b7000ac08640505c0438700010c81702804460b7000101417010071a0b70038456040505c04387000282e020ab38260b7000131802008604e0b7000282e8f00860260b700010141701007160b7000ac080a0b80802b97
  | 7, 4, 2 => 0x10140200a844e0b7020282e0601094300b8000282e010d84c16487000ac0864050080227700010141701006c60b700010c80a0b8142a0b70001014170086c1741700010141701007200b70038456040500802277000101402008631e0b700029481702804300b7000101402228604e0b7000101417010605e0b700010158e010041c0b7000fc080a0b80802337000ac0802008604e237
  | 7, 4, 3 => 0x10140901004460b700010141704814020b700010141701007260b7000101417009b0c00b70002804181c09c260b7000102e021288d560b7000282e010706c260b7020282e06010a4300b800011c81001004300b700010140200bbc4e0b7000000810010041c0b6000ac080a010543027700010140200863240b700200080a04808020b700010141701644300b70001014da01054300b7
  | 7, 4, 4 => 0x1f810141703008021880001014af010a430ae700010140901004260b700010141701005c60b7000c8080a0b80b2c0b700654080a0b808020b7000ac141701004d813700012960a010044e0b700010e60d01004300b70005c04011184c1648700010140d01038700b700010141701063280b70001014af0109430ae7000102e020088c17417000102e021488d560b700010142100860360b7
  | 7, 4, 5 => 0x282e0200a64260b700010420200860460b700010141701063300b700010159701004300b7000102e1001094300b7000282e020a84c16487000102e2800860460b7000282e9e00860260b70001014060100430ae7000005604050d0040160001014017606c4e0b7000c8080a010044e0b7000ac08190680802187000282e0234860260b70005c04010708c260b7000b4581700860360b7
  | 7, 4, 6 => 0xfc1417010f8300b700010141701095720b700010141701007380b700010141701005d80b700010c80a10808020b700010140200839580b7000102e0200e6c460b700668080d01004300b7000c808170086c460b7000282e020a838260b700010c80a0b8a0020b7000102e10010a4300b7000101417010e016687000ac14170100426cf7000282e0250060260b700010141701063320b7
  | 7, 4, 7 => 0xc8080a0b814700b7000101417011d816487000101417010a5720b70001014020089c16687000c8080a0b854360b70001014173a804300b700384141701004260b70001004017609c460b70001014d101005c60b700028a21701060260b700010142101054300b70015c141701094300b7000b73c1701004300b700010141701674300b70005c04010c08c260b700068080a0b808700b7
  | 7, 4, 8 => 0x10149204808020b70001014020abb04e0b7000101417011d81c0b7000101417028941648700010141702805c60b700068080a010044e0b7000102e0200860b60b7000b4581701054300b7000282e020a860260b70001004250c09c460b7000b4c82c0b808020b7000100e0a04808020b70015c1417010a4300b700190141701004260b700010140200c044e0b7000101405270604e0b7
  | 7, 4, 9 => 0x10144606808020b700010c80a010a44e0b7000b4080a0b80802377000c8081701054460b7003b4141737004300b700010145504808020b7000102e02008634086700010141701005980b7000ac080a0b8088a18700316220a0b808020b7000101417028941c0b7000101417028a416487000c8080a028044e0b700028aa02008633e0b700010c80a010944e0b70001004290c09c460b7
  | 7, 4, 10 => 0x101402d20604e0b7000282e02129b0260b7000101417bc860c00b7000ac141701060701370005c0a010c08c260b7000ac080a140043027700010141702805dc0b700010141702805d80b70001014174f68c300b7000102e02009fc460b700013440a0b814020b7000101417028a41c0b700010140d0100417a170001014170c0e0c00b7000282e0500a64260b70001014b401004300b7
  | 7, 4, 11 => 0x1015a70b808020b7000282e050a860260b700000080a04804360b60001014172a004300b700274080a0b80b4c0b700010320d01094300b70031409280b808020b7000101417010201648700010c80a81008020b7000282e02149b0260b70001014170c0f0360b700190141702804260b700010141701006f80b7000110e0a04808020b700010141701694300b70001014010c1804e0b7
  | 7, 4, 12 => 0x101417016a8300b7000ac080a06808020e7000101402008603c0b7000c8080a17008020b700010141702805980b7000101534010041c0b7000119a0a0b814020b7000ac64040505c04017000124e0a0b808020b700010140902808020b700010141700b1c360b700010320d010a4300b7000101417010201c0b700010146501004300b7006a4140200863500b7000ac1402008604e137
  | 7, 4, 13 => 0x282e020084c17417000102e0200b1c460b7000acf80a2a808021870001014170086c163370001014920b804360b700010c80a0b808780b7000101417029d8300b700010140906808020b700010141714863560b700000080901004460b6000282e023b1b0260b700010150904808020b70001014af00838360b7000c8080a0b934020b7000100e0a0b804360b7000102e020c0f0460b7
  | 7, 4, 14 => 0x38456040505c0425700011820a010044e0b700010146f008604e0b7000ac34040505c04017000115e0200838460b7000102f1214860460b700010c80a0b900020b7000102e013606c460b7000ac08170109430237000100e1701004460b70001014178c8a4300b700314080a0b808700b70001014171a008020b7000ac080a0b8149c18700000080a048082a0b6000102e4000860460b7
  | 7, 4, 15 => 0x314080a010044e0b70001014090100416817000ac64040505c0a01700028420200860260b70001014514905c040b7000c8080a0b814960b700200080a0b9a4300b7000102e020088c16337000ac08640505c0425700011241701004460b70001014020089d9e0b7000ac0817010a430237000c8080a0b80b280b700010141701007580b7000282e2800860260b700010146502804300b7
  | 7, 5, 0 => 0x1014020089d560b70001015b10159c300b7000282e0279060260b7000b02e0200863600b7000ac08640505c0429700010c80a04808700b7000102e0200b38460b7000c814170086c260b7000c8080a72008020b7000101417010075e0b70001015ae51804300b7000101417029b0700b70001014170a9b0360b7000100e0a0b8082a0b70038456040505c04297000101417010075a0b7
  | 7, 5, 1 => 0x1014170126c1648700010c9b50b808020b7000101417da004300b70001014021c09c16487000101405009b04e0b700000080a01808020b600010141702820300b70002804017609c260b7000102e020086367b270001014920b8082a0b700010144204808020b7
  | 8, 0, 0 => 0x80a0b8041c1b05b80008870505c04010702e00000190101417010a416e000001014170086c16487001f0141701004301305c000080a4905c04010c02e000040505c04010c6dc170000221c141701004164880000064040505c042505b802d2040505c04013602e000040505c0a010c04c170000205c0401db060460b800000080ab6808021805b80064040505c040105a1a00032024c01417010041700002028581701004d80b8
  | 8, 0, 1 => 0xac080a0b8084a1805c00008170100430238982e000040505c1a020082c91000190282e0200860260b800010141701005e61805c00008178180802181182e00004438282e020086017000000ac080a0b808026c700000081701004460b243800080a8485c0401059220000a0b80802181384c17000020282e05010041c0b800000080a0b808309b05b80000040500830381382dc0000020282e024d06016e00020282e050100416488
  | 8, 0, 2 => 0x29c01701004301305c000080a0b9540a010c02e001b8020282e02008601700000010141701280300b70031408640505c040105c00056040505c04290c02e000040505c04150c0f017000020282f0301054300b800000080a0b8082a0b24380000040505d3c010c02dc00040505c1a02008381700002190141781808020b800000080a0b808d21805b80000040b808020e1182dc007c020282e02009fc170000202a1217010041c0b8
  | 8, 0, 3 => 0x20064040505c040105c000563f020282e02008620002d050b02e020086017000000101417010065c0b7000fc080a0b80802db05c00000e1020282e020082dc0004054182e010c06c170000001014510b808300b700010141706808021805c000080a5785c04013602e000000205c04010c08c16e00026e4141701004300b8000101402b2004302705c000f80a0b95404010c02e000040505c04010c68017000000101417010541c0b7
  | 8, 0, 4 => 0x102f1201004302305c000080a0b80802185c82e000043244414170100417000020282f1901004300b80001014170100431b305c002d2040500802181382e000040505c041500b3817000024182e0200860460b8000c8080a0b808022305c000080a0b8082b670c02e00004050b004010c09c170000206414af01004300b800000080a0b8082a1805b80008870505c0a010c02e000040505c04010c6ac1700000010c80a0b808020b7
  | 8, 0, 5 => 0x80a0b808526c05b80008640500802181382e000040505f7602008601700000010c80a0b814020b700000080a0b8084a6c05b800080a0b8080218dd02e000040505c1a050086017000000ac080a0b8083038700000081702804302305b800080a8485c0a010c02e00004054182e020a8601700002190141701060700b800010c80a8305c040105c00009300505c04013602e000f00505c04010c04c1700000010141702805320b7
  | 8, 0, 6 => 0x10141701054020b2440007e040505c04250c02e000040500803750c09c17000158137a0a0b80802188000c8080a0b808020b19c00008190505c04010702e00004052bc2e020c0e01700016810141700860360b800010141701004316105c00008190505c0401059220007c020295e020086017000020282e02ba860700b8006f0080a0b808021805c000002b0202804010c09dc0004054242e0200b601700000010141702854300b7
  | 8, 0, 7 => 0x1417010041c1305b80008bc0505c04010c02e000040c8282e020086017000020282e020a8f8300b8000101417016f8021805c000ae040505c04010c02e0002d0205c04010c08c17000024d02e0200860460b800010141701054020e05c00014178180802180982e000000505c04010982c90e00020295e02008604e0b8000fc080a0b808521805c000080a0b80940010c02e00000020282e020082e82e001581014170159002188
  | 8, 0, 8 => 0x101417e0008021805c000002d1605c04010c02dc00000505c04010c04c16e00020282fbf01054300b8001f0080a0b808020b2440000032020282e010d82dc0080020282e02009b01700015da4080a0b8080218800010141701060700b4340005a040505c04150c02e000000202842020086016e00190110e0a0b808020b8000b408640505c040105c0005604050b02e020086200004051442e020086017000022fc141701004300b8
  | 8, 0, 9 => 0xac08640505c04010c4000080a0b808026c0982e00000190102e020088c16e001901015090b808020b8000110e0a0b808030105c0000004050084a181382dc002b0202b82170100431000dc0c8080a0b808020b8000101402008604e0b43400008640505c12020082e000040505c04013608c170000202b6a1701004300b800000080a01005d82705b80009300500802181382e0007c020282e02008381700019010141702808020b8
  | 8, 0, 10 => 0x1264640505c040105c000080a0b8142a010c02e0000a0b808021809f10170000202b861701004300b8000ac080a0b804301b05c00008f40505c04150c02e000001901014170105416e00020282e02008384e0b80001014170100431c205c00015060b80802180982e000040505c04010c180170003e010141701004300b800000080a010a4302705b800080a0b808022705922000040c8282e05008601700019010141706808020b8
  | 8, 0, 11 => 0x10141701004313705c0005604320282e020082e001c8020282e02008601700002190141701005c60b8000b408870b808021805c000080ae385c04010c02e0002b020295e170100431000158102e0200860460b80001014e00b808020e05c000080a0b80802181382e00032020282e0200ae41700002718141701004300b80001014e00b808020b244000000a0b81402180982dc0004057142e020086017000020282e020088d560b8
  | 8, 0, 12 => 0x1015cb0b808021805c000080a0bf2804010c02e00004780282e020082c91000400101402008604e0b800010141737808021805c00008190505c04015082e000040505c04181c08c1700000000080a04808020b600000080a0b808303c05b800080aba05c04010c02e000040505caa02009b017000e4810141701004300b800010141702804306005c000080a0b80950010c02e0007c020282e050086017000020282e1001004300b8
  | 8, 0, 13 => 0x80a57808020e05b80000040505c026c0d82dc00001581014170109430e00000100e0a0b808020b7000b4141701004301305c000080a0100430271182e00032020282e050086017000023c01417010041c0b800010c80a0b8084a1805c000080a0b81402181382e0002d0205c1a0200860170000221c141701004d80b800000080a0b900021805b800080a0b8080218d802e0002b024c014170100431000000101417010058e0b7
  | 8, 0, 14 => 0x3b4080a0b808021805c000080a0b83404013602e000000205c04013608c16e000202a121701004d80b800730080a0b808021805c000080a0b8084b750c02e00004053802e05008601700019010320a0b808020b800010141702aa0021805c000080a0b81404013602e00000020282e020082c66e000001014920b808020b70000056040505c04290c3800080ad885c04150c02e000040500802181384c17000021901417010a4300b8
  | 8, 0, 15 => 0x8170100446ab05b800080a0b81804010c02e00032020282e020082d5d000020282e0200ed8300b80001014af0b808521805c00008190503404010c02e00000190282e020084c16e001f810141700860360b8000101402e7804302705c00000040505c04153602dc00040b80b9c010c08c17000020282fcd01004300b8000c8080a0b8082a0105c000080a5785c04250c02e000040505c0429ba86017000020282fca02804300b8
  | 8, 1, 0 => 0x101402008604fa805c00008c10505c04010c02e0003f020282e020a8601700015a00080a0b80802188000fc08640505c040105c000080a0b8084a1805a1a000040505f1c020086017000020281a020086016ae8003b4080a0b814021805c0000004052bc04010c2b9c0004438282e020c0e0170003e0c8080a0b808020b81f810141706808021805c800080a2a80802181382e0003f0205c04010c08c17000023c0141702804300b8
  | 8, 1, 1 => 0x81701060702305b80056040505c04010c04e001d0020282e0200860170000001014010c06c4e0b7000c8080a0b808022705c000f8040503404010c02e00000020282e021f06016e00000ac080a0b808a41870001014e40b808021805c0018a040505c04010c02e000000205c20020086016e001581014170100430238000110e0a01004302705c000080a0b808521805a1a0002b0505c04010c04c17000020282e0200860780b8
  | 8, 1, 2 => 0x10141781814021805c00000040505c0a0105921c00040505c04010c5c0170000505c04010c04c17d1800010140d01004302705c0006404053802e020082e000040505c0401b3860170000001004010c09c460b700010150901004302705c00008ad0505c04010c02e00000021901417010e016e0002190140901004300b800000ae0a0b808021805b800080a0280802181382e00000020282e0200ae416e00020282e0d01060700b8
  | 8, 1, 3 => 0x101402008604e0b40c000080a8c80802181382e000040505c04010c74817000020282e0200863880b8000102e02b2004302305c000080a0b814dc010c02e000040505c0415009b01700002029661701004300b800010141789008021805c000080a1605c02180d82e000040b808021811ccc170000001014020a8604e0b700000080a0b814020e05b800080a0b80802185602e000000219014020089c16e0002064141701004d80b8
  | 8, 1, 4 => 0xac08870505c04010c4002d2040b80802181182e000043202858170100417000020282e0214860460b80000014170100426cf05b800080acf05c04010c02e000041605c04010c08c17000020282e0212860460b800000081906808021805b8006404780282e020082e000040505c05640a860170001581014172a8080218800010c80a0b80ac80105c00000040505c0a010c02dc00000505c04013604c16e00c4810141701004300b8
  | 8, 1, 5 => 0xac080a0b81404010c40007e0a0b80802180982e00004050080218b089c17000b4810141701054300b800750080a0b808021805c0005a040505c04010702e001690219014170100417000000ac080a0b804301b70001015d30b808021805c000080a8305c0a010c02e000040505c8c02008601700002028581701054300b800010c80a0b804301b05c0005a040505c0401059220007c020282e02009b01700002598c80a0b808020b8
  | 8, 1, 6 => 0x5604320282e0200b800080a5785c02180d82e00004320282e020a860170000038456040505c04017000b4080a0b808021805c00056040505c1a0200862000040505c04010c754170000202a681701004300b80000056040b808021811b8005604054242e0200862000040505c03750c06c17000020282e02009b04e0b800010320a0b808303805c00000040505c045d0c02dc00043205c04010c08c170008f810141701004300b8
  | 8, 1, 7 => 0x1f0080a0b808303805c0000864052bc2e020082e000040500802181382d5d0000002804010c09c260b7000115e1701004302305c00008640505c0401ba82e00004050082a010c09c17000020282e0901004300b800010141701060700b5740018a32020282e020082e000040b80803750c08c17000000282e020c0e0260b70001014e00b808026c05c00064040505e06020082e000001581014170105430e00020641402008604e0b8
  | 8, 1, 8 => 0x11e00a0b808026c05c000080aeb05c04010c02e0007c0202804010c09c17000024c8141701004300b8000101417df814021805c00008870505c04290c02e0002b020282fbb0100431000b7810141701004300b800000080a06808020e05b800080a0b804301b05a1a00004055b42e020086017000020295e1701054300b8000110e0a0b8084a1805c00008f40505c04010c02e0002d020282e050086017000000c8080a0b808020b7
  | 8, 1, 9 => 0x12600a0b8082a1805c00008640505c040105a1a000000d01014170100416e00020282e0d01094300b80001260640505c040105c00000040b8084a181182dc0032020282e020c0e01700000010141702938300b7000c8080a8305c040105c00000040505c0401059a1c00040505c04181c09c170000205c04010c08c168680001015280b808021805c00009300b80802181182e000003e028aa020086016e000505c056400860260b8
  | 8, 1, 10 => 0x6a4080a0b808021805c000002b020282e2800861c00040505c0401760601700016810141701114300b8000ac08190505c04010c4000080a0b808ba010c02e00000021901417010a416e000202804010c09c17788000c8080a01004302705c00008730505c04010c02e000001901014170280416e00020282e0d010a4300b80000008640505c042505b80000040b80852181182dc00040505c04010c67c17000020282e0200861c60b8
  | 8, 1, 11 => 0xacf8040505c04010c400100040b80802181182e0000a0b80803750c04c17000168c8080a0b808020b800010141700860362305c0023e32020282e020082e000040b80802181182f65000000ac141701004301370001015b10b808021805c003a832020282e020082e000640505c04010c04c170001581014170105402188000c8080a0b918040105c00334040505c04010c02e00000020282e010c18016e0002029c002008604e0b8
  | 8, 1, 12 => 0xac080a0b808021813c000080a0b8082a181182e000040b80802181184c1700002190141701004460b80000008c10505c040105b8007e040505c04010702e00000020282e6f0086016e00020282e02e7004300b800012600a7005c041805c00100040505c04150c02e00004eb8282e0200860170001f810141701004164880020008640505c040105c00014af0b80802180982e000047802804010c09c17000020282e010c06c260b8
  | 8, 1, 13 => 0x80a0b814026c05b800080a0b80802186c82e0000a0b80802180982d0d000020282eaa01004300b8004c0141701004301305c000081706808021805a1a0003f020282e020086017000b78c8080a0b808020b800010141701054301305c00228040b80802181182e000040c8282e02148601700002190141701004260b8000018a040505c040105b8005632020282e020086200032020282e02258601700002064141701094300b8
  | 8, 1, 14 => 0x80a010041c2705b800080a0b808521805aba000040540c04010c09c170000001014020089c16487000001417010a4301305b801ea040505c04150c02e000320202a5017010041700000010141701038700b700010141701094300b574000080a0ba7804010c02e000040505caa010c06c17000000282e0212860260b7000ac080a7005c04010c4000080a7005c04016e02e000000219014090100416e00000101417010e016487
  | 8, 1, 15 => 0x118c0a0b808021805c000080a0b80802ec1382e000000202804010c09c16e00020282e5501054300b8000ac08f00505c04010c400008640505caa020082e000000505c04760c04c16e001f810141702804300b8001f0080a0b808521805c0000004052cc2e020082dc00040b95404010c08c17000020282e2101004300b800013b00a0b808021805c000f8040505c04250c02e00004438282e010c06c17000158c8080a0b808020b8
  | 8, 2, 0 => 0x10141701004304c05c000080a0b80852181382e000040505c04010c4cc17000020285817010041648800010c8870505c040105c000080a0b83402180d82e000040505c04a30086017000000102e010c06c460b70001015060b808303805c000080a0b81404014c82e00032020282e021286017000020282e02128604e0b8000b4080a0b808026c05c00008ad0500802181382e000044385c04010c08c1700000274080a0b808020b7
  | 8, 2, 1 => 0x5a4080a0b808020e05c0018a2d020282e020082e00004320282e050100417000400282e0200860260b800010150601004302705c00000040505c0a181c02dc0000020282e150c06c16e0000010141723008020b7005a4080a0b808020b244000080a1605c04010702e000040b81404010c08c1700000010c80a0b804360b7000101402008604eac05c00064040505c04290c02e000040505c041579860170000221c141701054300b8
  | 8, 2, 2 => 0x81701054302305b800080a8485c04150c02e0000a0b808021809f641700002598141701004300b800010c80a0b834040105c00000043205c04011182dc0004630282e0500860170000219015090b808020b8000110e0a0b8080218434000080a0b804301b05a0600000020280a010c09c16e000505c04010c08c260b80001014510b834041805c00008170680802181182e000040505c0a020a86017000024242e0200860460b8
  | 8, 2, 3 => 0xb4080a0b808303805c000080ad705c04010c02e00004320282e020082d0300000010141704808020b70001015c10b808021805c000080a0b816c8010c02e000040b80802181182d03000000ac080a0b808020e7000102e0200863662305c0000004320282e020a82dc002b020282f0301004310003e010141701240300b80000056040505c0401243800080a0b81546010c02e001da020282e020086017000020282e0d01054300b8
  | 8, 2, 4 => 0x110e0a10808021805c0005604054182e0200862000040c8282e010c06c170003e010141747804300b80001015720b808021805c000083b0505c04010c02e00169020282e050086017000022bc2e1001004300b80001014af0b808020e05c0000080020282e290c02df78040505c1a020086017200168101402008604e0b800010142c0b814021805c000080a5785c040105922000001581014170100430e00190fc080a0b808020b8
  | 8, 2, 5 => 0x10141700860360b57400000320202804011382dc00000505c02180d84c16e000001014e401004300b700010321701004302305c00009300505c04010702e00000020282e021282c90e0000010141701005c60b70000056040505c0a010c38010e0a0b80802180982e00004320282e050086017000000fc141701004308170000064040505c043805b80009300505c04010592200004052bc2e0200860170000202b5c1702804300b8
  | 8, 2, 6 => 0x282e0d01004301305c000f8040505c02180d82e000000b80802181184c16e00054242e0200860260b800000080a0b80802ee05b80000040505c04017602dc00040b8082a010c08c17000000101417010a41c0b700010320a0b8082a1805c00008bf320282e020082e000040505c05be0a860170000505c0a0200860260b80001178640505c040105c0000819320282e020082e00000020282e021283816e00000101417010a416487
  | 8, 2, 7 => 0x10141700860362705c0000004668282e020082dc002b16810141701004310003e0102e0200860460b8000ac080a01004302705c000000a0b8082a180982dc0004320282e020082d5d000020282f2501004300b800000c80a0b808021305b80064040505c05640082e00004052bc2e02008615d00015810141701060700b8000102e0200860460b574000080a5785c0a010c02e00004320282e020a80417000000110e170100430867
  | 8, 2, 8 => 0x200080a0b808020b244000080a9785c04010c02e001a90202804010c09c170000202bb81701004300b800010140200bb0302705c000080a8305c04290c02e00000020282e023b06016e00024c0141702804300b8001f0080a0b8082a1805c0007e040505c04013602e0002d020282e4d0086017000020282e4001004300b8001f008640505c040105c000080a8305c04250c02e00032020282e010c06c170000276c141701004300b8
  | 8, 2, 9 => 0x80a0b808d83805b800080a0b80802130592200000158c8080a0b80802e00000c8080a0b808960b7000101417010041c2305c00064040505c04150c02e000040505c04150c09c1700019010c80a0b808020b800000083b0b808021805b80008640505c04011382e000040505c04011182c91000000101417028a4300b700200080a0b808020e05c00064040b80802181182e000040b80802181388c1700000010141702894300b7
  | 8, 2, 10 => 0x64141701004301305c000080a0b8080218ec82e000040c85c1a02008601700002778141701004300b8000c8080a0b808037505c00008640505c0401059a2000040505c04010c08c170001f8101417011c8300b80001014e00b8082a1805c000000405008026c1382dc0000020282e020406016e000219014e00b808020b800774080a0b808021805c000080a0b808020e0982e00004052bc2e0200bbc17000023802e0200860460b8
  | 8, 2, 11 => 0xfc080a01004302705c00008f0320282e020082e000040505caa020082c910007a810141701004300b800200080a0b814021805c00000040502404010c02dc000a0b8082a010c04c17000023c02e0200860460b8000b47e0a0b808021805c00228040505c04010c02e00004052482e0d0100417000168101417010a4300b8000fc080a0b808303805c000080a0bbfc04010c02e0002d020282e0212860170001901014af0b808020b8
  | 8, 2, 12 => 0x40505caa020083817000020282e0500860460b800000080a0b8082ace05b800080a0b80b9e010c02e00004780282e020a860170000505c04010c04c16ae8
  | 9, 0, 0 => 0x20282e02008604e0b83e010141701004300b8020282e020086016ae8000282e0200860260b7020282e020a804300b802064141701004300b8020282e02008601681800010141701054300b700010c80a0b808020b7020282e0d01004300b8000102e0200860460b70202a121701004300b8020282e0501004300b800010141700860360b70221c141701004300b8020282e5501004300b8
  | 9, 0, 1 => 0x101402008604e0b700010141701060700b71f810141701004300b800010141701004d80b715810141701004300b8000c8080a0b808020b716810141701004300b800010141702804300b70202a0c1701004300b800010141701004300b7000101417010041c0b7020282f0301004300b80001014170100416487023c0141701004300b802029c01701004300b819010141701004300b8
  | 9, 0, 2 => 0x20282e0200860260b8020282e0200860460b840010141701004300b8000101417010a4300b700010141701094300b7020282e020086016868024c0141701004300b8020295e1701004300b8020282e0200dd4300b8000ac080a0b8080218702190141701004300b8b4810141701004300b802028581701004300b8020282e02b2004300b8
  | 10, 0, 0 => 0x10141701004300b7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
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
  | 0, 0 => 0xffffe38c003ffffffe6cffffffff00000000003ffc000000fffffffffc00fc00f00003ff0ff300000000ffffffffffc0000000000000000000000000003ffc000000fc0ffc00fc00fc00f00003ff0ff3e38f83e003f003f00f3f03f0cf8b0000000000000000000000000000
  | 0, 1 => 0xe00f800000000000000003f00f83000000000000e38c0038e0000e6c0000000000000000003ffc000000e00f800000000000000003f00f83ffffffff0000000000000000000000000000ffff0000003ffffff000000000000000e38c003ffc000e6cffffffff03f003f00f0000000000
  | 0, 2 => 0xfff000000000ffff003ffc000ffcfff18c63fc0ffc0ff0c7fc7f71f5ffffffff03f003f00f3f03f0cf8bfc0ffc0000000000000003ff0ff3ffffffff00000000003fffffffff0000000000000000000000000000e00f800000000000000003f00f830000000000000000003ffc000000
  | 0, 3 => 0xe38f83e003f003f00f3ffff0cf8bffffffffffff1c73ffc003fff193ffffffffffff0000ffc003fff193000e739c03f003f00f3803808e0a03f003ff03ff03ff0ffffc00f00c00000000fffffffffff8e0000e6cfff00000ffffffff003ffffffffc000e739ce38ce38cccb8e38cae6e
  | 0, 4 => 0xfffffffff0000ffc003fff00300000000ffffffffffc0000000000000000003f003f00f00000000000000000000000000003ffc000000ffffffff0000ffffffc000000fff00000000ffff0000003ffffff000fff0000000000000003ffc000000fff0000000000000000000000000
  | 0, 5 => 0xfc0ffc0ff0ffffffffff000000000000ffff003ffc000e6c00000000fffffffffffffffff00000000000ffff000000000000000000000000ffffffffffffffffffff000e739c03f003f00f0000000000e00f800000000000000003f00f8300000000fc00fc00f00003ff0ff3
  | 0, 6 => 0xe739c00000000000000000000000e739c00000000003ffc000000fff0000000000000000000000000000000000000ffff003ffc000ffc000e739c00000000000000000000000e739cfffffffffff8e38cae6e000fffff0000ffff000003fff003000e038003f003f00f3803808e0a
  | 0, 7 => 0xffffffffffffffffffc0000000000000000003f003f00f000000000000000000ffffffffffc00000000000000000fc0ffc0ff0c0fc0f307400000000ffff0000003ffffff000000000000000e38c003ffc000e6c00000000fc00fc00f00000000e601c707c1ffc0ffc0ff0c0fc0f3074
  | 0, 8 => 0xe739c03f003f00f0000000000000000000000ffff0038e0000e6c0000000003f003f00f3f03f0c00000000000ffff0000000003ff00000000000003f003f00f3f00000e08ffffffff0000e38c003ffc000e6c0000000000000000000000000000fc0ffc00fc00fc00f00003ff0ff3
  | 0, 9 => 0xe739cfc00e000c00003ff0e62e38f83e000000000000003f00f8300000000fc00fc00f00003ff0000ffffffffffffffffffc003ffffff000e038003f003f00f3803808e0a000000000000ffffffc000000fffe00f800000000000000003ff0f83000e739c00000000000000000000
  | 0, 10 => 0xffffffffffc000000000fff18c6303f003f00f071c735191000000000000ffff000000000000fff00000fc00fc00f00000000ff0fc0e7000fc00fc00f000038c0ff20000000003f003f00f3f03f0cf8be38f83e003f003f00f3ffff0cf8b000000000000e38c003ffc000e6c
  | 0, 11 => 0xe7000fc00fc00f00003ff0e62ffffffff03f003f00f3803808e0affff83e003f003f00f3f03f0cf8b0000000003f003f00f3800000e08ffffffffffffffffffc003ffffffffffffffffffffffffc003fffffffc0f800000000000000003f00f830000000000000000003ffc000e6c
  | 0, 12 => 0xffffe38cccbffffffe6c000e038003f003f00f3f03f0ce0afff000000000ffff000000000ff0000e739cffffe38cccbffffffe6e000e739cfc0ffc0ff0c0fc0f3074ffffffffffff0000ffc003fff003000e739c03f003f00f3f03f0ce0a0000000003ff03ff0ffffc00f00c
  | 0, 13 => 0xfc0ffc00fc00fc00f00003ff0ff300000000fc00fc00f00000000000000e739c03ff03ff0ffffc00f00cfff18c631c731c7333471c735191e38f83e003f003f00f3f03f0cf8b000e739c03f003f00f0000000000ffffffff00000000000003f00f83000e739c00000000000000000000
  | 0, 14 => 0xe38c003ffc000e6cffffffff03f003f00f3fffffffff00000000fc00fc00f00003ff0000000e739cfc00fc00f00003ff0e62fff00000ffff0000003ffffff000e38f83e003f003f00f0000000000ffffffffffff0000000000000fffffffffff00000000000003ff0ff3
  | 0, 15 => 0xe38ce38cccb8e0000e6c000000000000e38c003ffc000e6c000000000000e38c0038e0000e6cfff00000fffffffffffffc000ffc000e739c0000ffff000000000000000000000000e000003ffc000e60000e739cfffffffffff803808e0a000000000000e38c003ffc000e6c
  | 1, 0 => 0xffffffffffff0000003ffffff0000000000000000000000000000000e38f83e000000000000003f00f8300000000ffffffff003ffffffe6cfff00000ffff0000ffc003fff003e38f83e003f003f00f3ffff0cf8b0000000000000000000000000000fc0ffc00ffffffffffc003ff0ff3
  | 1, 1 => 0xfc000000fc00fc00f00000000ff0ffffffff00000000000003ff0ff3fff18c6303f003f00f0000000000fff00000ffffffff000003fffffcfc0ffc00fc00fc00f00003ff0ff3000e739cfc0ffc0ff0c00000000000000000fffffffffffffc000e6cfc0fff9cfc00fc00f00003ff0ff3
  | 1, 2 => 0xffff003ffc000000000000000000e38c000000000000000e739cffff0000000000000000ffffffff00001c73ffc0000001930000000000000000003fffffffff000e739ce38ce38cccbfff8cae6e000e739c00000000000003800e02e380000003f003f00f3f00000f88
  | 1, 3 => 0xfc0f800000000000000003f00ff3fffffc00fc00fc00f00003ff0ff3000e739cffffffffffc000000000e38ff3fc03f003f00f3f03f0cf8b00000000fc0ffc0ff0c000000000e38f83e003f003f00f3f03f0cf8b000e739ce000e000c000038c0e62000fffff00000000fffffc000003
  | 1, 4 => 0x380003ffc000e08000000000000ffff00000000000000000000fffffffffffffffffe6c00000000fc00fffff00000000000fff000000000fc00000000000ff0000e739c038003800c000000000000000000e38ce38c0038e38cae6ce38f83e003f003f00f3f03f0cf8b
  | 1, 5 => 0xffffffff0000ffff003ffc000ffcfff0000000000000000000000000000fffffffff0000fffffffff00300000000ffff0000000003fff000000e739c0000e38ccc8000000e6efc0000000000ffff000000000ff000000000fffffc00f0000000000000000000fc000000000003ff0000
  | 1, 6 => 0xe739c0380e38cccb803808e6effffffffffff0000ffc71ffff19300000000fc0ffc0ff0c0fc0f3000fc0000000000ffff0038e0000ffc000e739ce38cffffccb8e38cae6e000e739ce000e38ccc80038c0e6e000ffffffffffffffff8e3fffe6ffff000000000000000071c000190
  | 1, 7 => 0xfffe739cffffffffccbffffffffefff18c001c001c7330071c730191e38f83e003f003f00f3fffffff8bffffffffffffe38cccbffffffe6ee38f83e003f003f00f3fffffffffe00f800000000000000003f00f83fff18c630000000000071c735191000e739cffffe38cccbffffffe6e
  | 1, 8 => 0xe739ce38ce38cccb8e38cae6efffffffffffffc00f03ffffffff3000e739cfffffffffffffffffe6ee38f83e0fc000000000003ff0f83000e739cffffffffccbffffffe6e000e739ce3fce38cccbfe3fcee6e000e739cffffe38cccb8e38cae6efff18c63ffff0000003ffffff191
  | 1, 9 => 0xe739c000000000038e38cae6e000e739c038003800c3803808e0a000e739cffff0000003ffffff000000e739ce3ffe3ffcfffff8cfe6efff18c6300700070030700704181000fffffffffffffffc003ffffff000e739cffff03800c3ffffffe0a0000000003f0ffff0f0000000000
  | 1, 10 => 0xe739cffff0000cc8003fff002fff00000ffff1c73003ffffff190000fffffffff0000ffc003fff003fff000000000e38c003ffc000e6c000e739ce38ce38cccbfff8cae6e0000000003f003f00f3ffc000000fff18c630000ffff337ffc000ffd000fffffe38ce38cccb8e38cae6e
  | 1, 11 => 0xffff83e00000fc00000003f00ff3fff0000003f003f00f0000000000000e739cff8ce38cccb8e3ffae6e000e03800380e38c0c38e3808e6e000e739ce38ce38ccc8000000000fff00000000003f0003ffc000f8800000000ffff0000ffc003fff003000e7000e000e38cc038e38c0e6e
  | 1, 12 => 0xfc000000003fffff0000000e038003f0e38c0c3ffff0ce6effff8fe303f003f00f3f1ff3df9bfff000000000ffff003ffc000ffcfff18c6300001c73334000000191000e739ce3fce38cccbffffcee6e000e739cffffffffffffffffffffffff83e003f0ffff0f3ffff0cfff
  | 1, 13 => 0xe739c0000e38c0038e0000e6cfff0000000001c7300071c000190ffffffffffffffffffc003ff0ff3000fffffffffe38cfff8e3fffe6f0000000003f003f00f0000000000fc0ffc0003f003f00f0003f00f83fc0ffffffc00fc00f00003ff0ff3e38000000000e3fc003ffc000fec
  | 1, 14 => 0xe739cffffe38cccb8e3fffe6e000e739cfffffffffff8e38cae6effffffffffffffffffff03f0cf8bffffffffffff03f00f3fffffff8b0000000003f00000003f03f0c000ffff83e003f003f00f3ffff0cfff00000000ffffe38cccbffc000e6cfc0ffc00fffffc00f03ffffffff3
  | 1, 15 => 0xe3800000000003f0003ffc000f88000e739c0000e38ccc8000000e6e000e739cfffffffffffffffff0001c707c1ffc0ffc0ff0c0000f3074ffffffff00000000003ffffffffffff18c6300001c7300071c000190fff000001c731c7333471c000190fc0ffc0003f00000003f03f0cf83
  | 2, 0 => 0xe739cfc00fc00f000038c0e62fffe739ce38cffffccbfff8caffe0000000003ff03ff0ffffc00f000ffff83e003f003f00f3ffff0cf8bfc0fff9cff8cff8cfcb8e3ffaffffc0000000000ff8c003ffc000ffc000e739ce38c00000038e38ca0001c707c1ffc00fc00f000000f0070
  | 2, 1 => 0xe38fffff03f003f00f3f03ffff8b000fffff00000000000000000000fff00000ffffffffffc71c000190e3ff83ff03f003ff0fff03f0cf8f000e739ce3fce3fccfb8e38cae6e000e739cffffe38cfff8e3fffe6ffffffc00fc00fffff03fffff0fff03f003ff03ff03ff0ffffc00f00c
  | 2, 2 => 0xffffffff0000ffffffc000000fff0000000003f003f00f0000000000000e739cffffffffffc0038c0e62ffffffffffffffffffc000000fff000000000000ffffffc000000000fffffffffc00ffffffc003ff0fff00000000ffffe38ccc8000000000fc0ffc1ffc0ffc00f0c003ff3ff3
  | 2, 3 => 0xfffe739cffffffffffffff8caffe000e739cffffffffffc000000000000fffffffff0000ffc003fff003ffffffff03f003f00f3f03f0cf8b000e739ce38cffffccbfff8caffee38fffff03f003f00f3f03f0cf8bfc0ffffffffffc00ffc003fffff3fc0ffc00fc00ff8cf03fffff0fff
  | 2, 4 => 0xe739cffffe38cccbffffffe6e000e739cff8cff8cfcb8e38cae6e000000000000ffff003ffc000000e38f83e003f003f00f0000000f8b00000000ffffffff0038e38cae6cfffffc00000003f0003f03f00f8bfff0000003f003f00f3f00000f88fff18c631c731c73334000735191
  | 2, 5 => 0x3f00000003ffff0c000000e739ce38ce38cccb8e38cae6e000fffffffff0000ffc003fff003ffffffff0000ffffffc000000ffffff18c6300000000000000000191000e739c0000ffffffc000000e6e000003ff03ff03ff0ffffc00f00c00000000ffff00000038e38ca000
  | 2, 6 => 0x3fffffffff000e739ce38c0000cc80038ca00200000000ffff0000003ffc000000ffffffff0000fffffffffc000ffffff000000000ffff000000000ffcfc0fff9cffffff8cfcbfffffffff000e739ce38ce38ccc8000000e6ee38f83e0ffff03f00f3fffffff8b
  | 2, 7 => 0xe739cff8fff8ffcf8ff8fbe7e00000000000000000038e0000000fffffffffc00fc00f00003ff0ff3000fffffe38ce38cfff8e38cae6f0000000003f003f00f3800000e08ffffffff0000ffff000000000ffc000e739ce38cfffffff8e38cafff00000000ffff03f00f0000000000
  | 2, 8 => 0xe38c0038e0000e6c000e739cffffe38cccb8e38cae6e1c707c1ffc0ffc0ff0c0fc0f3074000e739c0000ffff0038e0000e6cfff0000000001c73000000000190fc0ffffffc00fc00f00003fffff3fff18c6300000000000000000000000e739c03f003800c3f03f0ce0a
  | 2, 9 => 0xe739c00000000000003800e0200007c1ffc0ffc0ff0c0fc0f3074e38f83e003f0e3fc0f3ffff0cfef000e739cffff0000003ffffff000000fffffffffe38cfffffffffe6f000e739cffffe38cccb8e3ffae6e000fffffffff0000ffc003fff0030000000003f00000003ffff0c000
  | 2, 10 => 0x3f0000003ff03ff0ffffc00000cfc0fff9cfc00fc00f00003ff0ff3fff18c63ffff0000003ffffff000000e739cff8ce38cccbfffffae6e000e739cffffe38cfff8e38cae6e00000000fffffffffffffc0ff07c00000000ffff0000fffffffff003000e73ffe3ffe38ccff8e38cfe6e
  | 2, 11 => 0x3f003ff03ff03ff0ffffc00f00c000e739c0000e38c003ffc000e6cfffffffffc00fc00f00003ff0fff000e7000fc00e38cc03fffff0e6e000e038003f0ffff0f38e3808e6efff000000000fffffffffc000ffc000e739cfffffffffff8e38cae6e00000000e38c0000003fff8ca000
  | 2, 12 => 0xfff00000000003f0003f00000f88e38ff3fcffffe3fccfbfffffffef000e739c00000000000000000000e38ff3fce3fce3fccfbfe3fcefef000e739ce38ce38cccbffffffe6e1c700000fc0ffc0ff0c0fc000074ffffffffffff0000ffc003fff003000e739cffffffffffffff8cae6e
  | 2, 13 => 0xfffffffffffffffffff8e38cae6e000e739ce38cfffffff8e38cae6efff000000000ffff003ffc000ffc0000000003f003f00f0000000000000e739cffffe38cccbfff8cae6e00000000ffffe38c0038e0000e6ce38f83e0ffffffffffff03f0cf8be3ff83ff03f003f00f3ffff0ff8f
  | 2, 14 => 0xffffffff0000000000071ffff193000e739cffffe38ccc8000000000ffffffffe38ce38cccb8e38cae6effffffffffff0000000000000000fff1806000701c7303071c70419100000000ffff0000000003ff0000fff18c631c001c00300000730191000fffff00000000ffc000000003
  | 2, 15 => 0xe7000fc00fffff038e38c0e6efff000000000fffffffffc000fff000e739cffff0000003ffffffe6e000e739c00000000003ffffffe6e000e739cffffffffffc000000e6efff000000000fc00003ffc000ff0e38f83e003ff03ff0ffffff0ff8f000fffff00000000000000000000
  | 3, 0 => 0xfff18c6300001c7333471c735191e00f800000000000000003f00f83fff18c63ffffffffffc000000191fffffffffc00fc00f00003ff0ff3e00f800000000000003ffff00f83fff0000000000000000000000000ffffffff03f003f00f3f03f0cf8bffffffff03f003f00f3ffff0cf8b
  | 3, 1 => 0xfffffffff0000ffc003fff003fc0000000000fc00003ffc000ff0fff18c631c731c7333400000000000000000ffff0000fffffffff000fff18c631c73000033471c735191000e739cffff00000038e38ca000fff00000ffffffffffc000000000fff18c6300000000003fffffffff
  | 3, 2 => 0xfff000000000ffff003ffc000000e38ff3fc03f003f00f3f03f0cf8bfff18c63ffffffffffc0000000000000701cfc0ffc0ff0c0e00c2064fff18c630000ffffffc000000fff000fffffffff0000000003fff000ffffffff03f003f00f3f03f0cfff000e7f9fff8fe38cfcf8e38fbe6e
  | 3, 3 => 0xfffff00000000000003fff00300000000ffff00000000000000000000000003f003f00f3f03f0c000000e739ce38ce38cccbfffffffff000e739c0000e38cccb8e0000e6efff00000fffffffffffffffffffc1c707c1ffc0ffc0ff0c000000000fffffffffc0ffc0ff0c000000000
  | 3, 4 => 0xe739ce38cffffccbfff8cae6e000e038003f003f00f0000000000ffff800000000000000003f00f83000f83e003f003f00f0003f0c003e38f800000000000000003f00f83000e739cffffe000c03ffffffe620000000000000000000000000000000000000000ffffffc000000fff
  | 3, 5 => 0xfff18c631c73000000071c735000fffffffffc00fffff03fffff0ffffff000001c731c7300071c735190000fffffe38ce38cccb8e3fffe6f03f003ff00000000003ffc00f00ce38f83ff03ff03f00fff03f0ff8b000fffffffffffffffc003fff00300000000ffff0000ffc000000000
  | 3, 6 => 0x1c707c1f0000fc0ff0c000000074ffffffffe38cfffffff8e38cafff00000000e38c0000003fff8ca000fc7ffc1ffc00fc0ff0c003ff0ff7ffffffff0000ffffffc000000fffffffffff00000000000000000000ffffffff03f0ffff0f3ffff0cfffffffffff00000000000000000fff
  | 3, 7 => 0xfffffffffff0fff0ff3f03ffcffbffffffffe3fce3fccfbfe3fcefef00000000ffffffffffc00000000000000000fffffffffffffc000000000000000000ffff003ffc000ffc000003ff03ff00000fc00000f000ffff83e0ffffffff0f3fffffffffe38ff3fcffffffffffffe3fcefef
  | 3, 8 => 0xffff0000003ffc00000000000000ffffffff003ffffff000fffff3fce3fcffffcfbffffcefff0000000000000000003ffffff000fc0ffc00fc00fffff00003ff0ff303f003ff000003ff0fc00000000c00000000ffff0000003ffffff000fff000000000ffff000000000000
  | 3, 9 => 0xe38fffffffff03f0ffff03ffff8bffffffff03f0ffffffff03f0cfffffffffff0000ffff000000000000fffffffffffffffffffffc000ffcfc0ffc00fc00fc00f03fffff0ff3ffffffffff8cff8cfcb8e3ffafffffff83e0fffffffffffffff0cffffffffc00ffffffffffffffff0fff
  | 3, 10 => 0xfffffc00fffffffff03fffffffff00000000fc000000003fffff000000018c631c730000334000735001fc0fff9cfffffffffff8e3ffafffffffffffe38cffffccbfff8caffe00007c1ffc0f0000f0c0000f3000ffffffff00000000000000000000e38f83e0ffffffffffffffffff8b
  | 3, 11 => 0xffffffffffffffff003ffffffffcfc0ffc00fffffffffffffffffff3ffffff9cff8cfffffcbfffffaffffc0ffc00fffffc00f00003ff0ff3fffffffffffffffffffffffff000fff0000000000000003ffc000ffcfff00000ffffffff003ffc000ffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6db6b5adffffebad003ffffffefcffffffffdb6fdb6faafffedffafcfffffffffedafedaffedb7ffffff92494a52ffffffffffd2492005036db210844925cb2d003ffc950afcfc0ffc00fc90fc90f50927ff0ff3e38f83e027f027f05f3f03f0cf8bdb6def7b924a924aaae4924af000
  | 0, 1 => 0xe80fa400fc906c90550927ff0fb3249210844104e38c0038e0840e6c4920000049254925003ffc9502b0e80f80006c906c90550927f50fb3ffffffff924a924aaae4924af84c4924a529ffff4925003ffffff2b06db210844925ebad003ffc950efcffffffffb7fab7fafff6936afd4f
  | 0, 2 => 0xfff210844925ffff003ffc950ffc492084214805480500057c5750b0ffffffffb7fab7faffff93faffcfec0fb40024902490550927ff0ff36db6b5ad00000000002db6dffafcffffffff924a924aaae4924af84cec0f90006c90ec90550927f50ff34924a529db6f4925003ffedff2b0
  | 0, 3 => 0xebafa7e9ffff6ff55f3fffffffbb924def7bb6da1452ffc0036af103000def7bb6da0000ffc0036af003b6df7bdeb7fab7fafffa83a8af4f03f003ff036f036f0af6d800f00cb6db5ad6fffffffffffae9a40f6ffff6b5adffffffff003ffffffffc249e739ce38ce38cccb8e38cae6e
  | 0, 4 => 0xdef7bb6da0000ffc0036af003fffb5ad6fffffffffff6d9200d4f8209024027f027f05f1201200503fff210844925db6f003ffc950afcb6db5ad60000b6daffc000000d4f6db6b5adffffcb2d003ffffffafcfff210844925db6f003ffc950afcfffb5ad6924a924aaae49000084c
  | 0, 5 => 0x4805480500096c9502b0fff210844925ffff003ffc950ffcdb6def7bfffffffffffffffff7b300000000ffff4925001249200000000000006db56db5551b6db507b3a69f73dca7f8a7f8dfb28328ad4fe00f800024902490550903f00f83000000006c906c90550925b507b3
  | 0, 6 => 0xffffffff924a924aaae4924af84c6dbe739ccb2dcb2d88bffe9daafcffffffff924a924aaae4924af84c249210844925efbd003bec950ffcb6df7bde924a924aaae08208a84cb6df7bdefffffffffffaebacaf6f9244a5294925ffff00124a4af500b6df13c427f0b7fa5f3a83a08f4f
  | 0, 7 => 0xfffffffffffffffffff6db6afd4f92494a52b7fab7faffd201200503b6db5ad6fffffffffff2c9200d4f000000004805480500006c050030db6def7bffffdb6faafffffff2b0fff210844925fbef003ffc950efcfc0b5800fc90fc90f50925b50ff31c707c1fd80fd80fa0c0fc0f3074
  | 0, 8 => 0xb6df7bdeb7fab7fafff28328ad4fb6d210844925ffff003ae8840f6cc30d836027f027f05f3f03f0c7834924a529ffff4925003ffffff2b0e38b02c027f027f05f3f01b00f8bffffffffdb6ffbefaafffedffefc6db210840000820800249000084cfd2ffd29fedafc90f52db7fffff3
  | 0, 9 => 0x6dbef7bdfedaea88ccadb7fffefee38f83e026d026d05f2d03f0cf8bd80dec00fc90fc90f50927ff07b3b6dfffffb6dab6daffc0036afd4fa28f03c027f027f05f3a03a08f0b4924a529924a24905524924af503e80fa40024902490550927ff0fb3249e739c8208820888a08208a84c
  | 0, 10 => 0xdb6def7bfffffffffff6db6af503cb29866127f027f05f1715735593924000004925ffff001248000500fffb5ad6fedafedaffedb5b50ffffc0f7800fc90fc90f50927bd0ff30000000025b025b0551b01b00783ebaf83e06ff56ff55f3ffff5cfbb249210844925ebad003bec950efc
  | 0, 11 => 0xfc0ffc00fc90fc90f50927ff0ff3ffffffffb7fab7fafffe93eaff4fffff93e427f0b7fa5f3f93f0cfcfb6db5ad6b7fab7fafffa81a00f4fb6db5ad62490b6daffc001200d4f924def7bb6da34d2ffc0036af503fc0f90006c90fc90550927f50ff36db2108449254925003ffc950afc
  | 0, 12 => 0x6dbef7bdffffebadccbffffffefee38f83e027f027f05f3f03f0cf8bfff210844925ffff003ffc950ffc6dbef7bdffffebadccbffffffefe249e739cca0dca0d88a0ee0da87cdb6def7bb6da1042ffc4136af003ffffffffb7fab7faffff93faffcf0000000001250125001248000000
  | 0, 13 => 0xfe4ffe52fedafedaffc927ff0ff392494a52fedafedaffc001200503249e739c832d832d88b2ca08a84cdb618c631c731c7333471c735191efbf93e427f0a7f85f3f93f0cfcfefbff7fdb7faa7f8dfb6936afd4fffffffffb6dab6daffed93faffcf6dbef7bd924a820888a4924af84c
  | 0, 14 => 0x6dba5294db6febad88bffc950efcefbfb7ed27f027f05f3fb7ffffffdb6def7bfedafedaffedb7fff7b3fffffffffedafedaffedb7fffffffff6b5adffffdb6f003ffffffafce38f83e027f027f05f360360cd0b24921084ffff492500124920084cffffffffb6dab6daffedb7ffffff
  | 0, 15 => 0x249a5294e38ce38cccb8e1840e6e6db6b5addb6febad003ffedffefc6c9210844925ebad003bec950efcfffb5ad6fffffffffffffdb50fffb6de739ccb2dffff88b2ca08ad4c6db210844925ebad003ffc950efcb6df7bdefffffffffffacba8af4ffffb5ad6db6ffbefaafffc950efc
  | 1, 0 => 0xffffffffffffdb6faafffffffafc4924a529924a00000024924af000ebaf83e06ed06ed05f2db7f5cfbbfff6b5adffffffff003ffffffffcfff210842490924a55249120084fefbf93e46ff5effd5f3ffff5cfff92494a52924a924aaac000000000fe4ffe52ffffffffffdb6fff0ff3
  | 1, 1 => 0xfc0b5800fc90fc90f50925b50ff3efbfb7ed26d026d05f2db7ffffffdb698e6337f237f27f5611625503b6d6b5adb6dab6da0000036afd4cfdbffc84fc90fe98f52db7ff0fff34de7b9eda0fda0fa8e0ca08a84cfffb5ad6fffffffffffffdb50ffffdbfffbdfedafe98fdadb7ffffff
  | 1, 2 => 0xfff210844925ffff003ffc950ffc000000004925ebad001248000400249e739cffffcb2d88b2cb28a84c92494a5200001452ffc00000010392494a52924a924aaac9249502b06dbe739cebadebadccbfff9daefeb6df7bdeb6dab6daffe883a8af4fe38b02c027f027f05f3f01b00f8b
  | 1, 3 => 0xec0f900024902490550927f50ff3fffffc84fc90fedaf52db7ff0fffb6df7bdefffffffffff2cb28ad4fefbff7fdb7faa7f8dfbf93faffcf10404812d80fd80fa0c048000000f3cfcbf2b7fab7faffff03f0cf8b249e739ce288e288cca8a38cae6e49294a5249254925fffffc9502b3
  | 1, 4 => 0x6db210844925ebad003ffc950efcb6d210844925ffff0032c8000d4cffffffffffffffffffffffffffff92494a52ffffffffffd249200503fff210844800feda002db4950ffc249e739ca388a388ccb08308ac4e2496318ce38ce38c0038e38cae6cebafa7e9b7fa27f05f3f93faff8b
  | 1, 5 => 0xffffffffdb6fffffaafffedffffcfff210840000924a00249000084c492def7bffff4925fffffffff2b30004a529b6da00000000036af000249a52940000a288cc8000000c4efe4210004925ffff001b6c950ff092494a52ffffffffffd2492005034924a529feda4800002db7fff2b0
  | 1, 6 => 0x249e53942380a388ccb803808e4e492def7bb6da0000ffc5177bf09318606c1bd80fd80fa0c0fc0f3030fed210844925ffff003bec950ffcb6de739cebadffffccbaeb8caf6e249e7294e080e288cc88238c0e6eb6dffffffffffffffffaebeeff6f4920000000000000000514110090
  | 1, 7 => 0xfffef7bdffffffffccbffffffffedb618c001c311c7331071c730191ebafa7e927f027f05f3fb7ffffbbfffffffffffffbefeefffffffefee38f83e027f027f05f3f27f5cfbbe92fa529b6da2490552d93faff834920842100000000000514535090fffffffffffffbefeefffffffefe
  | 1, 8 => 0x6dbef7bdf3cee38cccbcf3cefe6effffffffffffffffffffffffffffffffffffffffffffffffffffffffebafa7e9feda6ed05f2db7ffffbbfffef7bdffffffffccbffffffffe6dbef7bdf7fee3acccbff3fefeee249e739cffffebadccbaebacae6e4924a529ffff4925003ffffff2b0
  | 1, 9 => 0x2496318c000000000028a28caa6c249e739ca388a388ccb88388ae4e6dbef7bdffffcb2d88bffffffafc249e739ce3ade3adccbaeb8cae6edb618c6314721472334710725181000def7bb6da2490ffc0036af5036dbef7bdffffebadccbffffffefe92494a52ffffffffffd249200503
  | 1, 10 => 0xce739b6da0000cc80036af002db64a529ffff5d77003ffffff3b0249fffffb6da8208ffe0836af84ffff210844925fbef003ffc950efc6dbef7bdfbefebadccbfffdffefecb2902406ff56ff55f3ffdb507b3fff318c64925ffff337ffc950ffd249ffffff3cee38ceef8e3cefe6e
  | 1, 11 => 0xffff93e46ed0feda5f2db7f5cffffffb12c427f0b7fa5f3691200d4f6dbef7bdffdeeb8cccbdf7fffefe249e13846384e38c4c38e3848e6e249e739ce38ce38cccb0c308ac4efff210844925ffff003ffc950ffc0000000024900000550001200003249e7084e184e38cc438e38c0e6e
  | 1, 12 => 0x4924a529ffff4925003ffffff2b06dbe93a46ff5ebad4c3ffff5cefeebaf87e127f027f05f3f17f3df9bfff6b5addb6fffff003ffedffffc92410842000014523340000001016dbef3bceffdebadccbffffdeefe249e739cefbdefbdddbbefbdafffffff93e46ff5ffff5f3ffff5cfff
  | 1, 13 => 0x249e739cc30ce38c88b8e28cae6cdb60000008211c7300071c110190ffffffffffffffffffffffffffff249ffffff7dee38cfff8e3eefe6f820902406ff56ff55f1249200503fe4ffe52b7fab7faffdb03fa0fc3fc0fff7bfedafc90ffc927fffff3efb210844925effd003ffc950ffc
  | 1, 14 => 0x249ef7bdf7dee38cccb8e3eefe6efffffffffffffffffffefbeeff6fffffffffffffffffffffdbfaffcfffffffffffffffffffffffffffff4924a529b7fa0120003f93faf280efbf93e427f027f05f3fb7f5cfff6dba5294ffffebadccbffdb50efefd2ffd29fffffdb5f53ffffffff3
  | 1, 15 => 0xeba2008049256ff5003ffc950fb8249e739c8208a288cca08208ac4effffffffffffffffffffffffffff14507c1f900a900aa0c0000a30442492108400000000000924950afcdb618c6318631c7322471c535190db6108421c731c7333471c310191fd2ffd29b7fab5b0f53f93faffc3
  | 2, 0 => 0xb6df7bdefedafedaffe8a3acaf6ffffe739cebadffffccbfff9daffe0360037b036f036f0af6d800f000ffff93e46ff5ffff5f3ffff5cffffc9fff9cff9cff9cfdb9e7ffaffffdb210844925ffbd003ffc950ffc249e739ce38cc30c88b8e38caa6c1c707c1fd80ad80aa0c0b40f3074
  | 2, 1 => 0xe38fa7e927f027f05f3f03faff8b249fffff924a8208aae0824af84cdb694a52ffffffffffd75d310593e3df83f627f027fa5fff03f0cf8fb6df7bdef7fef7fefffae3acaf6f249e739ce79ce38cddb8e3acae6ffffffc84fdb5fffff53fffff0fff01b001ad012501250036d800f00c
  | 2, 2 => 0x2492108400002490550000000d4fcb2da769b7fa27f05f36936af503b6df7bdefffffffffffaebacaf6fb6db5ad6ffffffffffd249200d4f92494a520000b6daffc000000503fedffed6fc90fedaffc927ff0fff00084210ffffebadcc9249200402fc0ffc1bfc9afc90f5c927ff3ff3
  | 2, 3 => 0xffff7bdeffffffffffffffbdaffffffffffffffffffffff6db6afd4f0004a529249000005500036af003f7dfdbf627f0b7faffff03f0cfcf249e739cebadefbdccbbef9daffee38feffbb7fa27f0ffff03faff8bfc0fff7bfedafc90ffc927fffff3fdbffc84fdb5ffbdf53fffff0fff
  | 2, 4 => 0x249e739cefbdebadccbbefbdaefeb6df7bdeffdeffdefff8e3acaf6fdb6000004925ffff003ffc9507b0a28b02c027f027f05f1201200d0bb6d6318cffffffff003aebacaf6cfffffc84b5b0b7faf53f93fa0fcffffb5ad6b7fab7faffff91b00fcf92418c6314521452334000625101
  | 2, 5 => 0x492481206ff54925003ffff5c2b0b6df7bdef3cef3ceeef8e38cae6e492def7bb6da0000ffe4936af003b6db5ad6924ab6daffc000000d4f0000000000000000000000000000b6db5ad60000b6daffc000000d4f0000037b036f01250ad24800f00000042108ffff4925003aebaca220
  | 2, 6 => 0x9249502b0249e739ca2888208cca08308a84e4924a529ffff4925003ffffff2b0fffb5ad64925fffffffffc950fffb6d210840000b6da000000000d4cfdbfffbdffffffbdfdbfffffffff249a5294e38ce38ccc9041000c4eebafa7e9ffff6ff55f3fffffffbb
  | 2, 7 => 0x249e739ceb8deb8dccb8ef8dae7e249210844104c30c0038e0840a6cfdbffdadfc90fc90f52db7ffffff249f7bdee38ce38cfff8e38cae6fa28b02c027f027f05f3a01a00f0bb6db5ad60000b6daaac000000d4c249e739ce38ce79cddb8e38caf6f92494a52ffffffffffd249200503
  | 2, 8 => 0x249210844925ebad003ae8840e6c6dbef7bdffffebadccbefbeefe6e145058164805d80fa0c06c050074b6df7bdedb6fffffaafaea8caf6c9240000000001452000000000100fc0ffd29fc90fc90f50927fffff3db618c63104210422244104250006dbef7bdb7faa3a8ccbf93fafece
  | 2, 9 => 0x249e739ca288a288cca88388ae4e00006c1bd80f4805a0c06c0f3030efbf93e46ff5effd5f3ffff5cfffffffffffffffdb6faafffffffafc6dbfffffffffebadfffffffffeff6c9ef79cffffebadccbbefffaefe924def7bb6da924affc0036af0034924a529ffff4925003ffffff2b0
  | 2, 10 => 0x3f002d6036f036f0af6d800000cfedfffdefedafedaffe9a7ffafffdb65ad6bffff5967227ffffff2b06dbef79cffbdebadccbfffffaefe249f7bdef7dee38cfff8e3acae6f000000004925492500126c0500304924a529ffff4925553ffffff2b3249e73ffe3cee38ccef8e38cfe6e
  | 2, 11 => 0x2d002d60125036f0ad24800000c6dbef7bddb6febad88bffedffefcfc9ffc84fc90fc90f50927ff0fff6dbef484fdb5ebadc43fffff0efeb6df13c46ff5ffff5f3aeba48f6ffffb5ad64925fffffffffc950fff249e739cefbdefbdddbaebacaf6f4924a529fbef4925003fffdff2b0
  | 2, 12 => 0xfff210840120b7fa003f90900fccefbff7fdffffeffddfbfffffffff2496318c0000000000208208a84ce79ff3fce7fce7fcdfbfe3fcefef6dbef7bde38ce38cccbdf7dffefe1c705816d80fd80fa0c0fc050074ffffffffb6da924affe4936af84fffff7bdeffffffffffffffbdafff
  | 2, 13 => 0xfffffffffffffffffffefbeeff6fb6df7bdee38cf7defff8e38caf6ffffb5ad6db6fffffaafffc950ffcc30d836027f027f05f360360c5036dbe739cffffebadccbfffbdaefe24921084ffffebad003ae9a40e6cf3cfcbf2ffffffffffff4bf0cf8be3bf83ed27f027f05f3f93f0ff8f
  | 2, 14 => 0x4924a529000000000005165bf0906dbef7bdffffebadccb6db6afc4efffffffff3cef3ceeefcf3cefe6effffffffffffdb6faaf6db6af84cdb6180600c711c7313071c7141914804a400ffff4925001b6fff02b0db618c631c521c5233451473519100094a5200000000ffc000000003
  | 2, 15 => 0xb6df7884fdb5fffff53aebac0f6ffff210844925ffff553ffc950fff6db6b5adffff4925003ffffffafc6db6b5ad00000000002db6dffafcb6db5ad6ffffffffffd249200d4ffff210844925ffff003ffc950ffce38f83e027f527f55f3f4bf0cf8b000def7b924a0000aac0024af000
  | 3, 0 => 0xdb618c6300001452334514535191e10f812026d02490552d03f0cf8392494a52ffffffffffd249200503fedffed6fc90fedaffc927ff0fffe92f80006db56db5553ffff50fb3fff6b5ad924a924a0024924af84cefbfb7ed27f027f05f3f93faffcfffffffffffffffffffffffffffff
  | 3, 1 => 0x94a5224900000ffc001200003fd2210004925fdb5003ffc950ff0db618c631c731c73334618625101492def7bffff4925fffffffff2b349218c6314520000334514735091b6df7bdeffffdb6faafaebacaa6cfffb5ad6fffffffffff6d9200d4f4920842100000000000d34d752b0
  | 3, 2 => 0xfff210844925ffff003ffc950ffcf7dffbfeb7fab7faffff83f8efcfdb69ce73ffffffffffd6596255031450781ed80fd80fa0c0e80c206492410842000034d2774000000503000def7bb6da0000aac0036af000e79f93e427f027f05f3f03f0cfcf249e7f9ff38ee38cecf8e38ebe6e
  | 3, 3 => 0x4a529000000000000024af0004924a529ffff49250036db6af000db6def7bb7fab7faffff93faf783249e739ce38ce38cccb9e79daefe249a52944104e38cccb8e0840e6effffffffffffffffffffffffffff1c707c1fd80fd80fa0c0d80a3044ffffffffda4fda4faae4da4af84c
  | 3, 4 => 0xfffe739cebadffffccbfff9daffea28f03c027f027f05f3203208d0bffff90842490b6da552d93f00fcf820d836027f027f05f120360c503e38f8080249026d0552d03f00f8b6dbef7bdffffebadccbffffffefe249210840000820800208000084c0000000000002490550000000503
  | 3, 5 => 0xdb618c631c73186322471c735090ffffffffffffffffffffffffffffdb6084211c731c7300071c735190249ef7bde38ce38cccb8e3cefe6e01b001ad0000000000249000f00ce38f83fb27fa27f05fff03f0ff8b924def7bffffffffffd24b6af50300094a52b6da0000ffc001200003
  | 3, 6 => 0x145058160000900aa0c000000044b6df7bdee38cf7defff8e38caf6f49242108ebad4925003fff9da2b0fc5ffc16fc90fc9af5c927ff0ff7ffffffff924ab6daffe4924afd4fb6db5ad60000924aaac00000084cffffffffffffffffffffffffffff249210840000000000000000084c
  | 3, 7 => 0xfffffffffffafffaffffb7fffffffffffffff7fef7fefffff3feffef000000006db56db5551249200503db694a52fffffffffffffdb507b30000000049256db5001b6c9507b00000037b024a00000ac00000f000ffffb7edffffffff5f3ffffffffff7dffbfeffffffffffffebfcefef
  | 3, 8 => 0x49200000ffff4925003ffdb502b0db64a529ffffffff003ffffff7b0fffff3fceffdffffdfbffffdefff4924a52900000000002db6dff2b0fe4ffc00fdb5fffff51b6fff0ff302d002d60000024a0ac00000000c000000006db54925001b6db502b0fff210844925ffff0036d8000d4c
  | 3, 9 => 0xe38feffbb7fa27f0ffff03faff8bf7dfdbf627f0b7faffff03f0cfcfffffffffdb6fffffaaf6da4afd4cfffffffffffffffffffffffffffffd2ffc00fdb5fdb5f53fffff0ff3ffffffffffdeffdefffdf7ffffffffffdbf6fffffffffffffff5cffffffffed6ffffffffffffffff0fff
  | 3, 10 => 0xfffffdadfffffffff53fffffffff4924a400fdb54925003fffff02b000018c6314520000334000625001fedfffdefffffffffffbefffaffffffffffffbefffffeeffffdffffe00006c1b900a0000a0c0000a30006db6b5ad000000000024924af84cfbefeffbffffffffffffffffffbb
  | 3, 11 => 0xffffffffffffffffaafffffffffcff6fff7bfffffffffffffffffff3ffffff9cffbdfffffdbfffffaffffc0ffc00fffffdb5f51b6fff0ff3ffffffffffffffffffffffffffff6db2108400000000002db4950afcfff21084ffffffff003ffdb50ffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 112 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 112 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 479 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 479 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 479 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 479 then wireAt i else 0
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
  | 5 => 3
  | 6 => 106
  | 7 => 1208
  | 8 => 757
  | 9 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb716e9cb235d69020b41afae
  | 6, 0 => 0x8970b7f9891714ea87ee0356864bb55a84f304bb7ffbadbb7dbfbbf57b90355579b0c5b77546fb5270f040026e96e2516c3ba8586b54977169ab5da4692c3e1067dc269264a8d4346458e7ed6360bd34630cbe4b5f9d2ec45eddcfe05ed28d295e62919f5c34f45e5b203e1a592eb28558c8859358c0880a57d69f475624480b549b8b38547897df53c29c4c52fc0fa44e6c99324db191404694c090462dc0593f95bfc43f7a84423cac987d3ca60a5a3be836963bd6e5fc37f2ebcd33911ca532f744692ed93d62293e6f4d26c1d4c922d942f82299bfa91a843286123043200e65cc8d085a0a3d082eaf3d07cb560e04ef5d78041fcc3e02132b2d01907279
  | 6, 1 => 0xfefe2cf3fbb9981dfb422f05f6606554f346a42ef0f9d369ee997e15ed85150ced734f7cec0db7fce6a72611e55d4664e446d0bde219e260e13d9533e0d0c36ddec8ed83dde97a67da4cc548d8f22367d6ffb46cd3498514d04df409ce522e14cd6cbb8acc0c2b24c20c212abf020716b3149fb2b1bbaaa7a39211fda2dc2244a1ebb58a9f2ba79f9c6531169709c9fd94aa2ed9920e5c7d91ce773f8f71a4c18b7658a989bb9abb
  | 7, 0 => 0xca807f80ca67d530c902a490c51f0e90c1013f00c0f1ef80bd989630bcbc8620bc14fd20b30fd1d0ae9daa00a6e173a0a4627ff0a448bfe0a35e04f0a26a48d09fcc3120998f6710990f8f609882cc40975d7d209717e6809380fd408ff05a508d2564308c5f60d08c240fe08b920dd0845c53907c812d8079d593f079c6dbe078f1ee8077787380769d0c807689f95072f7f9a0703f3cf06795472065e0f1505f4b6be05e56fe505adbcb605097b7404f27c6e04da411704c274a204bc7839047e33be046c56c704311bd20402e11603bc41f30329e569031c44c00313303702e3c52702dd727602b1e7b602af72fa02a5da07019d61e401701e9d00fcbcf6
  | 7, 1 => 0x1a034a5019edad7f19dac725193520121931313f19269e7118fa936918f6745818780cfb18696a681863685e185335d217bf34b4175808f0174d9cd017496375165ad6cc163e723d158a5a4a1536f5a0150e0c8d14e04d8314a4e7c0146ac20b146759381447746a142c76a413b0aa69137d159a13525e141338119412e3be4f1275333812344f22122a507612041d4311bef23911a3e92210f0ded710d0e74110cb24df108117201023c85f10215d4f101631ce0fd04d310fc78a690f944e600f63c4990f6354fd0f5e160e0f51ff090ed0b87e0e9dc66a0e820af00e3a65150e262e370e02eb100ddfc2d80dc3730b0dac57240d03cc140cebf57e0cd582ae
  | 7, 2 => 0x26bde4b626b72d6c2690bff9268b58172604191425fbf88525d052f325be996725771f2b2557a55d24d1ae5b24a7126b2409cb5223f4142323d89a0723bd7fd6239e17062372d72e235fd2db233d998e2334551f231151c222e324e622cbbd5722a62f7222776461226d897322508b892248501022253089220049b521c0453221aab8b8218e6eda2175bda52115402d20ed85b020e5525020bfad6f20ae5540202a4f9d201c7a392014f6c61ff036351fc4db351fc36eba1f83d1e61f732c101f60509a1f5c86281f545e271e509fbc1e502afe1e164d8a1df253671daf3f791cf51ab41caf01861cadccc41c71e4881bf5e1041bb5f8361b86f3c51ac3bdb2
  | 7, 3 => 0x35a094a835001e8d347febe2343c79b93413512933af252d338d7ef4336560ba33444f00332632b232f0501732de07dc32607e9c325712c73235ea0d3202a67731cb1f3231aae3a530fdd95130f8a76830ea050630be63353096061d30166e862fce003c2fc3c1782f6a0f682f2ce4cc2eecde952eeb9d9e2e8bd2fe2e5863012e1cd4c82e17c79a2d3c4e342ce16d0d2c70379f2c2992942bb5200b2b8d7b032b87e9732b57d14a2b03cfe62b021c002a9d14172a97ccdf2a1133ed299da084295b615628f77bf628e7344628a985ec2899f5ac28727a44285c4dd9283e128928370b722822d25f2800a8b127e6f2c827bb9ff52795f4ba27848d5326cf67d3
  | 7, 4 => 0x449cab7f44557dd64434ab2043c02be14387326542d04324426a40324238d4a841fd432741c1df4a41665d3f413e9ec74128b858411993224062af3140383abf3f9cedd33f61959f3f341a963f0b15ba3f0028873eb2e1db3ea0d5ee3e87bd2c3e7a741d3e0eeced3e06d4c33dcb5fbb3dafcb1d3da1925e3d0073ef3c87c1cc3c766e513c58ab683c0ba7ee3b93f4723b56b80b3b38293d3ae7c3353ab1f0823a5f686b39b5888339a231d3399419c3398eef703985848b39732b50396b9b11390fcfdc390fc92638dddf4338b4604b386bca8c3862d51737dc43873785e04c375409f43737d64936e9b4de36b585e2367e9fd23652973f35d77e8e35d2ac59
  | 7, 5 => 0x50d1b4cd5098d8a650705f92505c8c794f9b58fd4f8194784f52c2784f475a144f3dc68f4edfaee24ec64ed34ea8df604e04851c4db3d8414da34dc14d7ce0cc4cd089404cc975b84cafc42b4c940c4e4c573e6d4c34361f4bdc2bbb4bda97b44b9d19a84b582f4a4b55cbb84b4d97c54b4903c74add0e754ac5b9a74a50ca294a35a3c04a2ee50c4a256f294a1c65924a011a0449f3b1cf49d40fe949d14abc4981728e4974c047497468f2494dc8ea494aa0a1492d7257491384b748d1af4748a6ca1648a084564841fa0347763c8c4763d51246fa7c9546aed44446a7880d4653db0b461ee80046168c2a45791cda4563981445553f88453e4056452a8d1e
  | 7, 6 => 0x5c19f3645bf87bce5bc1c96e5bac8a5f5b5bdba75b3480da5b30b8b05a9eb6445a659f5159c5b10e599f2c875971058e595449c55929a9da58ff5b2158952d38587d24e657e148c157bc353557b3b76857b36da4578f333a577cac4657655bba574d37c25744e28d57119e305710b03a56f9ffcb56b3e7e056a319c956875f76567a8d0755e5f96d55deb7e25566d9d95565e3aa54ff0d6654f92f2554d4de2454c5c3a154bc5ae554ac180854ab2a7e5498acb35476faa35442c4755431929653f79ead5392541d537e628e53580fea533d8a4952d7e4e852bb119b529eb8125283bea751f84f4f51bceae651b27c0b51477d60512b010a5127d96850f773b7
  | 7, 7 => 0x6a8e928069fa57be69f72db069cc384c69bc5eab691a3e0b69031bbb68e334806889e07368631a7e6861f127680d4dc5678286006770f194676adaf16748e19f673ef01566dbb40166b9e8b766991e53669225b2668ca7776602c52a65e53f2065a550f96522b22b650594a464e7d4c564e4a61b64bc79c5647e4f74641f140363e0daa363d7187c6368653462fb681962d50a1d62ccf2c461f528b461c4ca0961b2090b6181971b60c2b5c860ad96c660674cdf5fe8db155fd8ab745fb94ce95f57bf115f543a115f4c0a025f2c42f95efcf9fa5ed797795e7a48b85e1e3d015dd4e3c05d94d62e5d5b06ee5d2738d75c8581a55c539b3d5c37febe5c35b785
  | 7, 8 => 0x79fe75a079804da5796f777578bfda437897571878860f8277dab3ce774daf85771ff8517713c9a17708dc6a76cf6a3a769a714c768628ac76689af4762ce7f975fda0f175f6368475ae762f75ab53c2758401bd7567283f7516bf667497e3b574846fdc746f14e6744c28c073dba243738729f87318b350731551ac72c5d43972b66a1272562a0c72378e6172226be5721be5d971bb686170cca95270833a4e70607915705255ab6fea429c6fd187b46f4873c36ee49ddb6eddba5a6e872d706e80cff66e3e3e586def1a866dd17aba6d9b5d6c6d6ce8176cb6ebe16c88d6456c8448876c543ca86bec7d266bdbbe3f6b9d1d1b6b606f4e6af397156acca3e3
  | 7, 9 => 0x83374c6b8322bf5c82f8317e82eac36982c7909582649a2081e5b6b781c22b9281b2184081a401858171442e8159c9f0814e4b048141899c80c26a0880b9885780b0623380761e00800163fe7ffa9d427fcfd85c7fa104557f7740317f570ff07f16c98d7f0181c57eeb25197ee6df907ecb9a337ea358697e9f91a07e8f65687e89b94e7e36f1407e1a41d17e0913087ddef6827da77efb7d87add67d78da657d573e807d3b79e17d0d2faf7d033f977ccf0fb37caee35a7c7c8b577c558fa17c35fc257c27f26a7c23b9497b9f24317b7fc5097b63ff1f7b5f54757b4e07a07b3c6fc47b2cdee67b22aca07b205a2c7af6e92c7aa2ea437a4dbe1a7a33cbf2
  | 7, 10 => 0x8f2cd8398f1371988ef38f198e9fe9448e446f9c8e05d5a68df3f5888deb1aab8de4625f8da15e9c8d6196138d5dc5be8d5449188d3346fe8d0962348cdd274a8cd964bb8c4c21488ba4d5568b313f378b05909f8b00c48f8afb01f28aba84428ab73a938ab5742a8aa4cf7d8aa159518a6c67b38a4a0af68a34159e8a11c3458a0281fc89a815928986d4e3896d434e88ba372488afa992880948ff87f5ddf087e6404787c8eeca8754b390874ed8ad86d5f17886a6bff68698f625868e9052867a87588624ab3a861c2e0f860a47fc85ad787d854b18bd85325e86851d46a4849e6af384948c6383fc51d983bda70983b5fb2483b3d10983a1def08395fa12
  | 7, 11 => 0x9f774de49ef1b5419ee8402f9ecfa8da9e40d3f99dede79d9d693aad9d5e80fc9d2587949d16f8909cb2a2349caf28c39c6c5b109c5cfa4a9c542b6c9c084eca9befbcf09bed21319beccdd89b875ffd9b11dea19b0e5f319b06e3989ad50d4099f07409999572f6993a63059876011e981dae7298018b6697c0d07d97b63d4197a95787979656a296e4dc7b96dbb83896b54cb996ad3332969ecea095ccbce59555e7ed948cf35893f25271939604c392c712f79210642891efb2f6919a97cf91594fe8913fc5b29127c9dc911ea9a89113a2ba90faa97290f27a0090e847ba909eb996906cc8fd90662afa9063591e8ff1716e8fe80ac78f9568fc8f3d7c9e
  | 7, 12 => 0xae98a93cae46bcf3ae42d19aadcaebecadab6a14ada54cd5ad4b575dad3007c6ac9c2eb1ac65e7a8ac52b293ac523555ac013418abc4f88babb18747aba21d90ab22fdfcab1e6490aafa63baaacff15eaa66fef0a9ca24e7a9873909a964a337a9430d46a920185fa8dc3fafa8cdcb30a8a797fda84c7657a82b1c4ca8093000a7d8b92da75ba966a6e34638a6daaecca6b3d68ea699e0a7a67bea5ba637c91aa5f5ae79a5b70c88a56f79faa5577d20a53e5d47a5037e37a4dddfcfa48c7509a488fc3ea4102773a3cd5518a3b21c07a3673945a3120dc9a30fcab5a22fb625a1bba7cca151c6b3a11191f4a106e3f1a0b572eaa02c1f6aa000b1c99f78bc5b
  | 7, 13 => 0xbc8a20bebc1796e1bbc864ccbb34bab4bafc974ebace1b3bba7e2584b9d3c315b98de3f4b966b376b9042b79b8e2c6edb88be143b846c6edb8154242b7ae08a2b7a087e6b777c4cfb7599c14b73dbb3eb739b4d9b72f2cf1b71603e4b678c9cab665f7e0b5f12616b5ece8e1b5c738d6b574d8fab5371cfab5191e3eb4c678f3b4acccbbb4272e5cb3b8a345b3a760c3b398956eb378ead8b36dc083b3199e44b2de4f3db26e81a5b21132e4b17be717b16f8f89b151df95b12126ffb0e010e0b0d7be6db0d173beb0c05a58b03607c1b01f7f16b0040d53afe89d7eafb0dd90afa095e0af586127af473628af1e1cf4aef18a41aedc33f9aec6dd05aeac7f4f
  | 7, 14 => 0xccede6cacc57ed5fcbbc089fcbb25aa7cb8446cccb6777e5cb03894ccad6874bca3e3972ca3cff01c9ff12a1c8c7fd60c8b0bf57c871f6cbc8341cbfc7e261f9c7dde41ec7d6cdfec7d43006c7778c84c681c795c639282cc5ba0898c59b4121c56630fac55a2a10c55a2346c506b13dc4fbddbbc4f17584c4a1cf13c47709d4c45af3f8c427aa15c412c2bac3f6374ac33a5035c30144a4c2cd0c77c2ad4645c244f79fc21e179cc219e298c1ef4465c1ae50e5c1609695c11c134cc0e45179c07bc497c03691f8bfee87bcbfb67be1bf9a88d3bf7ad17dbf55d6cbbf40bc43be388ac1be14056cbdfb7090bd56e148bd343ab3bd0f724abcd86f7ebc9c0c5f
  | 7, 15 => 0xd8b711f5d89f5d74d8977a01d860e58bd83d9c09d8124109d80e85afd7dd553cd7c20fdfd7bd0ddcd7b78622d7b762f6d7b2e0cad796074cd72631afd654ba97d64c5e49d6324223d600bbaed5f04245d5c22955d5b7f70fd4fca1f7d4f9c91cd4a27a0dd4550fcad43ee6d4d411b917d4035e0ad3e17c61d3c5372bd3a72901d39c51fed2fd7436d2f411f7d28a48fcd276c351d1d4c5dad1b7c9a9d1a91410d17e2e37d1740445d146d3add10f5981d0e5cc5ed0dc7e4fd0166dfdd0070b00cffe75a4cfb91ec9cfa4cb5dcf8f7048cf19ba4bcf1008b0ce9ae0cdce85770ace4da72fce143b7dcdf784aecdd1fc9ccdbe22e3cd7830fccd3d5fe9ccf611f9
  | 7, 16 => 0xe5331b8ce4fa7372e4b95571e4a125cde4205b86e41a55bfe4002b32e3f14ce3e3d9d697e3adb03fe3ac261ee3a2571ce391f66be35afae6e2e25028e2409462e2269ec9e20e9720e1a61f3ee13c0a65e123dac1e0ec539ce0c3e70de08e32fbe0183b01dfda4876dfcc4edcdf7e4a35df5e8ecfdedefa8ade98d7abde635fcdde495e59de4894d4dda7b50cdd8c6fafdd1950dedc9f5b07dc536908dc3ecb7bdc2f9540dc203b73dc1e7956dc16dd87dc154f48dbef145fdb8b9fa6db80ec10db126aabdae8fa02da4d867dda2b0fa7da208f12da17b84ad9e79230d9c529f5d9bfef42d9af3a99d9adeb45d9521e35d93f7461d92f797bd90dbaecd8c95059
  | 7, 17 => 0xf5cfbdb3f55246cef4f61812f4c4b163f4a87c20f4959a9af494a606f4737d4cf4694b06f43e127df4182a96f40e2feef3e928d1f29d48ebf26ec657f264f621f1e5d68df1750b6bf0f635b8f0b3b958f0af8180f05a6807efac982cef4cb20aef2bee39ef23c38bee95e064ee5c41c7ee573222edcb0e42ed36b700ecfb6a2aec1a55b1ec0db7fcec0929b4ebc656c8eb7388ebeb5f082aeb1eb0d8ead661aceab87239eab83054ea86bbddea724ce4ea1e3f88ea151f54e95de944e8f0a037e8975068e83af8b5e7f9ecdfe7d97a98e776c717e72f4d8be6904ae3e668c321e6496543e618b202e602ac70e5ffc96de5fe8281e5fce83be58477b0e56d3d5b
  | 7, 18 => 0xffed5e5cffdf9f6affd52eb8ff86af3aff3d0c90ff27f417fe611dbdfe0093cffde20363fd998430fd84175bfd5d2f32fd4ed7b7fd3d3e3efd0dbf9cfce2295cfcaf981efca4eae2fc79fb90fc792c06fc64b55cfc38c45cfc098cb2fbdf11d5fbc5e539fb34167ffacff10dfac55874faa06856fa51a22ff9ff19d6f9c1622cf9b12052f9a9375ef93ef3d4f90d54b9f8f72775f8e60afef8d3c12bf8bf6ecff88b93dff8718d19f85763bff85107b4f7cbc771f78595cbf7610cd8f73aca35f6be1b59f6a56695f6819ca5f6787feaf665e77af6606554f65f197bf60933ae
  | 8, 0 => 0x143b447a13b9b29913753dcd13741cbf12afea60121250461207000811f56dd811f2fca41148f4dd1134d98b1133706110bf01891082a12f0fc3b1df0f3fa5900f3ad1d20f0eb80d0ebf39420e5a47ce0e0815b50dcb36fc0cd062b30c773f860c5d09e50c51f0e90c0d30c80bfe0a830a944c7d0a39349c0a165c0409d68ccf09b19a3509362f25091c8009090539cd08f35af2089092cb0833f08107db97c807c4f17b069910f8068a022606507192060e483705dedabf0542e9eb053879fc04d9263804c063540455b2390428183103b7b6530335e21d02364b0c02259117020738450177affb01203cb5011ae94c00e34df100ddf2a3009aa86a00274461
  | 8, 1 => 0x2af013f42a709c152a03bd0c29cf964b29c14690298a64c9294880552946da2728c7ba93281f543527dc96a027b71d742795f4ba278bc2742788a41f26e82b0126516308254a64ef24ebbc02247c3e7f24792cd82406283b237cdf752337f35b22a83ace227957f7223364cd217a73ff20ed85b020d53b2f209f6777207588742073dbac1f6c42e51f521a9e1e4a28f41e1533201dedaf2f1d6cc1251d12c60c1cca14431c4f9d401c21cf931bfa5e071b3c369e1b23c1681aea0a4d1ab270b81a8a871e1a80a4a91a19358c19d9378518841622185592fa17beeb92179e92531795e897165c071915ecdf7b15d5932115c9f8f4158378621526407d1472a59a
  | 8, 2 => 0x3ef803273edd560d3ebff62d3eaffdf93e95daab3e8e344a3dd5d1c13d5b38783d4653de3cecc7523c82caf53c7335f03c72e43a3c6a999e3c5a87423bef7fd43ab903833a5d6d8d3a4adc8f3a3de66b39b9f00639b588833958a0f3394f079338e13390386f3fd637933a55378e462f375cae6737599ab23739210536b8da2f36703f893670394336650291360eea82360b263135758c3a34f24128343d60ba3415ef49340a2dc3330fd5ca32f7a62631caa44b2efa42272ed6cecf2eaf12402eada9342e4d59812de250752dc2dfc42dbc729b2d9c2f0a2d85324f2d3e919c2d194d4a2c76797b2c70379f2c6412602c1b908a2b6edaf12b61d0852b1fd485
  | 8, 3 => 0x56bc14ea5628883b55ca6f1f54faa4b654c439e7548865cf547a381d53f686ff53a138d552c743405288adbf5259d3f651fdb13b5169f3c25148bef55146eedb50a4bc874f8c4ec84f47666b4ea4dd984ddd2f934d8b8bdc4d654bd94d1f0d0a4c976bcf4c197ce34b8bd08649c0774448729a87485d335648262bfc47e83f48479eb2bf475dbbe84732c7a14719203d46710d20455186bb451304ac44fac76444bce07c4464ac9d43ce3f7143cc67174328eb0143007ac442a96605426ce24241f729fd41ee016441a5e610416b83fa4157e9544127055141082a1640fbaa5140e84f8e404f1c0b404bf1993ff68f7c3fb6052e3f96d4a93f2f8ff33f2081f1
  | 8, 4 => 0x6992b6f76990f250698745fb696c7d4d6905f1de687be4eb686b79bd6820446d67fd978d670c27f9668492776673a3f3658d4dec653f8376650d0185649c97a1642c250c63e0daa36379968f632cf898630cd1b062e4a82462df2e2261cbcfb861ba2ea661aab76f619d587e615fcb71611f4c9560e2837260b4fdac5ffebdc45faa0f485f0070025ed797795e7a48b85e76f40d5e39d9dc5dfdfb1f5d9313835d16d8ca5cd9d4965c4f4d0e5c2d31435c19f3645c09abb45bc117205b642e405b4549cd5ad63cb15abc8ed05a9e160e5a04d7e25985c23758d3deb9586cdc5d5843cc145709eed657071c3856f6dacc56e8bb2356d70d6f56cab36256be7b5a
  | 8, 5 => 0x800163fe7fd0a08c7f4e6f717f3218677eb1fcf27e6dab6a7e66cd0b7e439ce07e22d36f7e1a41d17df89e587d8efbe07cd1c3137c9d6db97c64df8a7c5139427c35fc257bf5a68f7ba151157b9511f57b34b1e67b0689127a915ed17a7d51517a73dcc5796de2c778bbf1df789c2ad678684b4e76f5200b769239d87656ba3b7646b1b3761042237583527675799391744b2fc67432ac4a741e585273f5bfea73c806ee723112c2722f1a60716e180b70c409cc709f29e0701cc08b701382ee6ffb47d66ff842d26fe334a96efb5b9c6ecbe70b6def14606deb298d6ddf9bf86dc9ac696dbc6b376db13d6a6be59fe46bdfc9916aad1ab56aa6156169f7689d
  | 8, 6 => 0x9676bde9961097e395a5e4029501a08594a40e8994354ce093ed392e92e0a5cc92b76c1d924c0e4492271bc39222e770920cf37f91d4f78c90bdf7529089b0019073265d9052b663904481bd8fd5b8278fac9e2b8e6174548e2c693f8e2a5d028dbb17a38d6ad0bf8d6196138d1ef3018ca08ee28c564a1f8c2c63ac8c11d1b58bf8ef468bd5dd3d8af699a08addefd28ab1aaa88a4c21108a31c07589e55ab8890870db88895147887d9a7e87d44ae6878bfb7786ca8c49866a8faf863e8dca8635074885e9baae85096e75848e7339847d64f584515c62843c7a3583a2a3aa8335bccb82bdd06b8269d1828245fc6c817a4a4980f86743808328c3805cdfa1
  | 8, 7 => 0xac36fad4ac0707d9ac03c689ab31a285aae6729eaa8f5ebaaa179779aa0ea173a9dcb0daa9873909a918adf2a8cdcb30a8836763a87d0737a854886da8249728a81cf1a1a7d86a90a7d6ccb2a7b45779a787170ba7451c10a729c84aa6cdad9ba6c36e48a637c91aa4c972f6a4b1058ea477a994a44f8f04a31aba40a2856c09a250b03aa1f93924a11191f4a0d911b6a02f27be9f665d639eb0b8559e7fde839e6b37349e2ebeaa9d99e6009d7dd3be9d74f3089d4346a79d1ccf2c9cc2dcc39c2db8489b2729919af4a6149ae477109a6fb1559a24df7599e605dd9980045f99563c299953801d9838f144980b9786973ed5bb971576b396f806e596d0746a
  | 8, 8 => 0xc5b466f5c57106b6c56e85b2c541960cc51ebd74c4fea445c401c7bcc3fbbc62c3c94e1ec3951c46c31a71ffc2f82f95c2838668c24ca125c2054b3fc1c961a3c1a17268c1905420c188a4c0bf932072bf604b5fbf203be4bf043721beaa9bedbe46a967be28080dbe137c31bd930d4dbd343ab3bd29a123bcfc50b1bca76cc7bc493651bbe65413ba6412eab94a71c2b8acea46b893fc46b7687b7fb7304f88b6e1f9a3b6b87180b64c94f2b5f3d32ab54ee1f2b4bc9425b4b78cccb3a73663b398956eb2f317fab270e6dfb1c03c6db1b9b89cb1835a13b12b8a76b0ba412eafb0ccd5aec60e88ae42d19aadbaaf93ad59fbe6ad2b887fad0ecbffac905a35
  | 8, 9 => 0xd70629ebd702bf77d6d9413cd6cc961cd58cc4afd56e1b5dd513ef94d4a43cbbd422d79ed33ae6d7d3360f72d3261dd9d2ffd68cd2ef6187d2ef3c3dd2e7ae7fd2cc32a8d292fa8ed220727dd20732cdd18f0176d136118ed0a58c92d0a04b2ccfa4cb5dcf2bfc21cf2a06eacf0f4546cee4c0d7ce88a557ce295b06cdfdc547cdf784aecd75390ecd2c68a3cd221a8ccd12eb77cd087d4bccf611f9ccb1442eccaea0ebcbf8a2e1cbeb459bcbc2a3a1cb82b72ccb644391cb4cccc0cb0bf4d2cacc134fcaada87dc9c2ec3ac9a9074bc93813c2c89dcc01c88e04d1c7b2b977c7a1eb60c78ef939c77f12c8c74fc98cc6961c3bc665ab70c65c11b6c5bd75a7
  | 8, 10 => 0xed407379ec49cb77ec06ed34eb9a0147eb693e5bea52f08fe9c11186e9699c09e945017fe8083267e7f270b6e79942e3e7919837e7484ecae6c9add1e6b6c017e682d354e5e6e061e5ca1755e5b9d19ce591dc4ae548998ee4f1973be4c3df4fe48b24f7e3e7eb29e37423f2e2b31bb3e2a438f4e2699555e2409462e1daa23be1693461e05891e7e052c65fe0183b01dfdc66f4df752a01df3590d5df3041e7dec9a6b6de2301cddde4342cddcd7784dd4e61d9dd32efe1dcdb46dbdcae7700db9620ccdb22e5a3daaf06cdda67937eda3e4308d9d7a6ccd9ce1a0cd98aad38d980a4dad96314cbd8a178c2d8a058a1d886ad6cd7a8729ed76b586dd744e4e4
  | 8, 11 => 0xff4ee851ff27f417fe2600bafe02d276fdcbb131fdae81a5fc566e63fc481500fbb07c3ffb8c9ad2fb7f6cb6fb7dff07fb692170fb443382fad91c3efa8ae9a3fa15893bf9f4cbb4f98822def9073b8ff8213c27f7e6f7f4f7e43a7df7cc7253f6b1a46cf65cc7a3f649ea54f5fca222f5cfbdb3f589f083f50052a3f4d53b27f42190f3f3f7ad9df3e99500f3b5d1abf3481209f2d2750bf29d48ebf2721ab8f1c13b9ff1b3c92ff1585dc2f110d2ecf0ec9208f0cb414af0ca0198efa70086efa22a00ef56e089ef463ff4ee43f5cfed4cb68c
  | 9, 0 => 0xfbb07c3ff98822decd087d4bb2f317faac905a35aa179779a31aba409222e77085e9baae7b9511f56992b6f7586cdc5d475dbbe83f2081f1343d60ba2eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x3204000064080000c8100
  | 6, 0 => 0x19020000000000000000280000001a21024020004040400000000000000000000009442048068840900800c8100c418240a000000040000003000000026c12a409443048040000001510812010000000200000000000000000000001c418240b883048168840900800000000000000344204805b04a90251081201
  | 6, 1 => 0xc418240a000000040000000000000000019020000000002884090080000000000000014420480400000005108120100000001442048068840900d1081201000000020000000e8840900d1081201a2102403442048040000000510c1201000aa20a000000071060902e20c1205000000000000000288409008000e101
  | 6, 2 => 0x400000004000000100000000a2102403443048068840900800c810000000000000000031060902800c81000000000000000000000000051081201a21024020000001800640805108120100190200000000000000003000c81006c12a408003204000000000800c8104a2102402003204100064080620c1205
  | 6, 3 => 0x64082000000040000000c000000040000000000000020000000544204806884090080000001
  | 7, 0 => 0x140020080800000060001420a000000180009080800401010001c2080000000000000028001010100000008004044140003080800000040000000c000000000000000000c1101000000000001841288409008000000000000000000000140080882d10c12010018220a00000000000000300055105
  | 7, 1 => 0xa0003841000408808000000100000000000000000000003000c110500000006000000180080080800161040001c20800028410000508080000000000000000000000c000000300000001000000020003841400090820000000000000002000000040064082000000000000000000000000000908080000000
  | 7, 2 => 0x2c20a00000010000b0828001210100014208000000000000003000000000001420800000004000a8820000e1040000000600000004000000300000000a2102402000000000040880d1081201000000000000000000000008000000000000000003044040001082000151040000000000028404000108200000002
  | 7, 3 => 0x18002a88200006104000000020004040400000008010110500000008000000180000000000000000028020a0000000c0000003000000060001c20a00000000000000280000006000000018830481400000000000610100000008000000040009080800000060000000000000000004a88200000000
  | 7, 4 => 0x800028410000000300000006000000020000001000608808000000600000000000000100009080800141050002020388304814000000300000001001902000000000400000008000000000102202001004040000000000021040002c20a000000000000001800000060001420200040404002008080000000
  | 7, 5 => 0x420800000000000b082000000020000000c000504140000002800000030000000c000000000060882800000010000000c000000040000000000000040000000c0000000400800820000000600182202000284040000002800000000001420a00038414000a88200080105000000000010040400000020000a104
  | 7, 6 => 0x200400404000000280000000000000020000001800070808000000100000000000484100060882800000010001420800000014000000300000006000000000004841000070808000e105000042020000000800400828000000400000008000484168840900800000030002420200000010000b08200000004
  | 7, 7 => 0x10220200018404000708200081101000000020002841400010828000000000102202000000180040880800000000000000a00154414002a882000000040008020200000000000000300000006000142020004841400050808000000500000006000000000060880800021040000000800304404000000200000000
  | 7, 8 => 0x80000000800401040000420200204404000a082800000010020020800000010000000080000006001022020000001800000030010010400102202003204100005080800000000002c20a001544140000000800161040002c2080000000400000020000a1010000000000000000000508280000002
  | 7, 9 => 0x800000000000000000000005001822020002840400000000000000400000000000000000064082000000010002420a00000000000b0820010010400000000000000000000002000000000000c202000000000000000000000050010220200000018000000280002101000aa20800048410000000080040104
  | 7, 10 => 0xa2102402004004100060880800951040000420200028414002a882000000010000000800058414000000200000006000000040000000c0000003000161040000000344204804000000080000000000000000015441000000008000000000000004000000040060880800000000000000c00000018000000000081101
  | 7, 11 => 0x484100064082001011050001c2020000000000000008000e1010001c208000000040000000800000020000000200000000004088080000000000000000000001800070828000000000080208002004140000000800000000002c20a000000000000001800000000001420200000000000908080101105
  | 7, 12 => 0x3840400400828000e10100080208000000000000000001001040002420200000000000000300000000c418240a000000180008080800061010000000000000018000a082800000060020020800000014000a882000000000000000c0000000800030808000000500000000001544100000003620c1205
  | 7, 13 => 0x800000014000b08280100104000142080000000000000000000000000000000000000000060882800401010018220a0003840400000020000000100000000000000000009080800000000001c2080003840400010820000000000024202000384140000003000101010001c20a00000004002008080000000
  | 7, 14 => 0x800000018000000300000000000000020000001000000020000e10500102202000384040000003000021010000c202000184040000000000161050001420200000000000000300016105000aa20a000000040000002000021010008020800000000000000000000004002002020000000c006408200000004
  | 7, 15 => 0xc000384040009080800000000000000000154410000000000000000000000080010040400000008000210400024202000000140000002000000040010220200000014002a882000061040000000d442048040008080800551050000c2080000000c00000000000210500014202000084040000000800c1105
  | 7, 16 => 0x2820a0000001800000000000e1040000000c0000001800000030000000000000000000000040000002800151040002420200200414000a88200000005000000020000000400090820000000000000000000000000000003000000010002820a00038410000508200000001000aa20800038410000108280000000
  | 7, 17 => 0x300000000000000000000001800640820000210400000000000184040000000000000030000c20800000000000308200012101000242080004841400090808001210500000002000000080040082800000000000c2020000000c0000003000000060000000c000284040009082000c8104
  | 7, 18 => 0xc0000000400000020000e1010020220a000000180000000800000000008020200038414000000000040101000000000000000000000028000e1040000000a0000000400070820000e1010000000c0015441000000008000a10500000008000284100003080800000060002020200040404000000280000000
  | 7, 19 => 0x10040400000000001010100004208000000000000003000000050002c2080000001800608808000a10500000002000404040008080800000010000000c000484140000002000000000000000c000544100003082000000000000000a00000014002a882800000000000000000304404000000000000000
  | 7, 20 => 0xa0000001000000000000000300000000000544100000003000000000000c20800304414006408200000000000000020002841000000000000a1040000000800100410000000300000000000000000010040400070820005510500000000000000000080082000c81040000000a0002841400200808000e101
  | 7, 21 => 0x2c20a000000100000003000000040001c20a0000000000000008000000100000002000384100000002000551050000000d44204804000000000010101000242020000000400000000000000600024208000000000000002620c12050000000000000005b04a902000000000000000800048404000000300012104
  | 7, 22 => 0x8088280000005000802080041441400000008001210100020202004004100000000000c81040018220a0000001800408808000000000000000000000000000000000151040002c20a00038404000b082000121010018220a000384140000000000c11010001420800000018000508080040101
  | 7, 23 => 0x200000006000000020002841400000020000000000000002000000000000003000000010002c20800000000000b08200002101001022020005441000090828000000600000002000000040009082000121040000000c000284040001080800021050018220200000000000000300040101
  | 7, 24 => 0xc00000000006088280000005001902080032040000000018000000400080208000584100000000000c11010000000c003044040000003000000010001c20a000084100080082000801050010020a000000000000003000000050000000c000504140000002000141050000000800000000000000000000001
  | 7, 25 => 0x38404000000280000006c418240a000000140060880800000060020220a0000001800090820000a1010000000a00100404002a882000c1101001822020000000000010808000000100000008002544100000002000101010000000a000000100000001800000050000000200000014000000080000000
  | 7, 26 => 0x2a882800000040000000a00000000002a882800000000002420800018404000508200002105000802080010040400408808000000500000000000000040000000000061040000000a0000000000000008000a1040000c202000000180080082000121050002020200028414000508080081101
  | 7, 27 => 0xc000000000000003000000060001420200000000000508080000000000000080000000c000000200000001000000080003840400000018000210500000008000284140000002000c1101000000000000000000090828000e10400000000000384100000001800000050000000c00000000000000080000006
  | 7, 28 => 0x14208000000180000002000000040002420a0000000000000030000000600000000000184040000002800061010020220a0001840400000028000000000004208000000100001080800c110100004202000000180000000000c1101000aa20a000000180000000800811010000000800000010004088080012104
  | 7, 29 => 0x802080000000000000008010110500000000004044140007080800000000000000400000018000a88200055104000000000000000c0009080800021010000000400058410002a882000000060001c208000084040001080800c810000024202000000000000003000401010000000000404414000b08280000006
  | 7, 30 => 0x200000006000000000000840400000030000a101000aa20a0020440400000000000a1010000000000000018000000000006104000000080000000c00000008000000600014202000000040060880800000000000000c000284140000002000000030000000000038404000b08200000004
  | 7, 31 => 0xc00000018002a882000000060018220a00204404000000300000000000000000000000000000028000000000000002000000000009080800061010000000c004044140003080800000040001c2080002840400000010000000400024208000000180000000000000000010220200000018006088080000000
  | 7, 32 => 0x18220a00018404000b0828008010500000006000184071060902800000040000000a00018404000000200000006000000020003841400000000000610400000008000000180001080e20c12050002c2080000000000000000001210100000000001544140007080800c11010002a20800038404000000000055104
  | 7, 33 => 0x2420800000000000a8820001510400000000000000040000000801051050002c20a00000000000a882000101010000000a000000000000000800000050000000400000000002a8820000e1040001c208000000000000002000000060000000a001544140000002000000000000000a00058414000000000000004
  | 7, 34 => 0x24202000000040000000800121010000000600000000000b082800000030000000a0015441400070820009510400000000001544100000000000000000000000c0001840400000008000000600000000000000180000000000000060000420a000000000020080800161050000420a00000004000908080000004
  | 7, 35 => 0xa0002841000000030000000000014208000000180009082800121040001c202000000140064082000121010000420200000014000000300012101000242020000001800400828000610100014208000384040080882800000060000000000100410000a082800021010000000c00038404000000180100104
  | 7, 36 => 0x100404000a882000000010002420a0000000c0000000800000020000000c0000000000000018000000000000000000000180008080800401010000000a000000180000003000000000000000c0000000000000010000000600000000002044040000000800c81040000000000000004000808080000001
  | 7, 37 => 0x242080005841000090820001510400000000000000040000001800121010000000a0000000400000000000000500000000000000040000002000551050001420a000000040000001800000000001420a0000000c0000000000c8104
  | 8, 0 => 0x6000000180080882800000060000000800000014000000280000001000000080003841000050820005510500000008000000040000003000000040000000a0000000400000030005510500000002000000000000002800000040000000c002544100000003000121050000000800018410000000080006101
  | 8, 1 => 0x1c202000000000000002000161050000000c0000000000800820000000500000002001004100000000000000050000000a001004100000002000000050000000800038410000000080100104000000020000001400000008001610400000002000000040000002800121050000000a00008414000a88200000001
  | 8, 2 => 0xc00000018008008200101105000aa2080000000400000000004010100000008000584100080882800000000000000200000004000000200010101000000000000001800408808000000600102202000000100005080800000000000000a000000040009080800000040000000000000010000000280000000
  | 8, 3 => 0x2000484100000000000000060001c208000000100020080800000010000000200000010000000300000005000000080000000400000028001010100182202000484100000002000c1105000000000001841000000028000000500000002000000040000000000401040000000200000000000508280055104
  | 8, 4 => 0x1c20200204404000b082800000040002420200000010000000080000005000142020000000000000020000000400000000000000140040082800000010000000800000010000000000000005000000080000000400000028001510400000002000504140000000800000000000000800000000000000000000006
  | 8, 5 => 0x8001544140000002800c810400000002000000000000002000000010000000a000000140000000800000050000000c0000000000000020000000000000000000000040000002800000060010020a000000100000000000000010000420a000000100000000800000050000000800050414000000280002105
  | 8, 6 => 0xc000000040000002800061050000000a0000000400608808000000100000008000000000000002800151040000000a0000000400000020000000300080202000000000000002800000010000000c000000140000002000000010000000a000384100000002800000010000000000040404000000300000005
  | 8, 7 => 0x180000002000000060002a208000000100005082000000000000000800038404000308280000006000000020000000400608808000e1040000000a00000014000508280000002000000080000000400000030000a10500014202000000040003082000551050002420800000000000000000000000
  | 8, 8 => 0x4202000484100000000800000040000000200000004000000000000004001022020000001800000020000000500000008000000040000002800061040000000a000000180005080800c11050000000a000000140000000000000040001c20a000000000000002800000010000000800404414000000300000005
  | 8, 9 => 0x20000001800000008000a1040000000c0000001000000008000000400000002000284100000000800000040000420800000010000b082800151040008020200000010000000200002104000aa208000584140000002000101010020220a000000040000003000000030001c20800000010000000200000006
  | 8, 10 => 0xc000184040000002000061050000000a00000004000000300000005000000020000000400000020000210500000008000000140000002000000010000000c000484100000000800000000000000c00000014000000080000001000000020000001000000018000000100004202000000040000002000c1101
  | 8, 11 => 0x8000484100000003000161040000000a0000001400000008000000100020202000000100000002000c11050002c208000000180000000800021050000000a000000180000001000000040001c20a0000001000000000000000500000002000384040000003000161050000000c00048414000000280000000
  | 8, 12 => 0x2000484040000000800000000000000200000000000000000000005000000020000000400000000000a1050000000a00000010000000280000001000aa20800000014000000080002101000000080000001000000000000000600000000000000140000000800061010000000c00038414002008080000006
  | 8, 13 => 0x80000001800000028000000400000002001004100000002800000050001420a000000180000000000000040020020800100410000108200000001000000000000000400000000000000600200208000000100000002800000010000000a000000140000002000000010000000c00000010006088080000000
  | 8, 14 => 0x2820a0001841400000020000000100000004000000040000000800000000000000200000010000b0828000e1010000000c000000040000000800551040000000a000000000003080800000000000000c0000000400090828000000400000000000000000000003000121010000000000000004000000280000004
  | 8, 15 => 0x18220a0000000400050820000000500000002000000180000002800c11050001c20a000000100000002800000050018220200058414000b082000021040000000a0000001000000020000e105000000020000001800200808005510500004202000000100008080800801050000000a00000018000000200000000
  | 8, 16 => 0x20001841000000008000000100000008000000100000003000000010002a208000000040000002000000010000000000000010002a882800000060000000a00000010000000300000004000000000000001800000008001210100000006000000100000002800551040000000a00000010000000080000001
  | 8, 17 => 0x8000000100000002800141050002a20800000014000708200000004000000020000000400010808000000600000008000000000000000000161040001c208000000000000002800000050000000a000000100000000800000040000c208000000100000002000551040000000800018404000000300000006
  | 8, 18 => 0x8000000000000002000000040000000a0000001400000020010110500000002000000140000000800000040000000000000010000108200000000000000080000000000000008000000600000000000000140009082800000050010020a00000004000a882000000060000000800048414000000200000001
  | 8, 19 => 0x8000000000000002000401040000000800048414000000080100104000000020000001000000020000000000102202000000100009080800000000000000a00000010000000300000004000000020015441000050808000000100000002000284100060880800000050000000c00000018000000200000006
  | 8, 20 => 0xa000000040009082000000050000000c0000001000408808000000600000000000000180000000000000050000000a0000000000050808000610500000000000284140000000800000060000c208000000040000002000000040000c202000000000000002000061010000000200154414000000080000001
  | 8, 21 => 0xa000000180000000800000010000000a000000100001080800000000020a20a000000180000000800000040000c20a000084140000003000000060000000a0000001400000008000a1040000000c00000000000b082000c110500000002000000180000000000121040000000800038414000000280002104
  | 8, 22 => 0xc0020440400800820000a1040000000a00200414000000080000005000142020000001400000020008010500000008000504140000002000000050000420800000014000000200014105000000020000001800000020000000500000002000000140060882801011050001c2020004840400000000000e105
  | 8, 23 => 0x500000002000000140000000000000050001420a000000040000000800000050001c2020005841000000020000000400000008000000140000002800000050008020800000014000000080000006
  | 9, 0 => 0x140000002800000050000000800000004000000280000004000000080000000400000020000000100000008000000040000002800000050000000200000004000000200000004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 7 s ws hint
  | 2 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 3 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 4 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 5 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 6 => checkCutEntry dom_93 roots_93 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
private theorem z6_288 : ∀ i, 288 ≤ i → i < 301 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 288 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 301 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288)))))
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
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1307 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 1296 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1307 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640)))))) (range_split (range_split (range_split (range_split (range_split z7_656 z7_672) (range_split z7_688 (range_split z7_704 z7_720))) (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800)))) (range_split (range_split (range_split z7_816 z7_832) (range_split z7_848 (range_split z7_864 z7_880))) (range_split (range_split z7_896 z7_912) (range_split z7_928 (range_split z7_944 z7_960))))) (range_split (range_split (range_split (range_split z7_976 z7_992) (range_split z7_1008 (range_split z7_1024 z7_1040))) (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 (range_split z7_1104 z7_1120)))) (range_split (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 (range_split z7_1184 z7_1200))) (range_split (range_split z7_1216 (range_split z7_1232 z7_1248)) (range_split z7_1264 (range_split z7_1280 z7_1296)))))))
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
private theorem z8_704 : ∀ i, 704 ≤ i → i < 710 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 704 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 710 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336))))) (range_split (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416))) (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split z8_480 (range_split z8_496 z8_512)))) (range_split (range_split (range_split z8_528 (range_split z8_544 z8_560)) (range_split z8_576 (range_split z8_592 z8_608))) (range_split (range_split z8_624 (range_split z8_640 z8_656)) (range_split z8_672 (range_split z8_688 z8_704))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 46 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 46 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920938057358286022252372688896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_104444__k11_aux

theorem PEqualNP.Outside.V_meta_104444__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938057358286022252372688896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938057358286022252372688896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104444__k11_aux.upper, PEqualNP.Outside.V_meta_104444__k11_aux.lower⟩
