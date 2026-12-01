import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96941__k12_aux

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

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x1557155715571557155715571557155715571557155715571557155715571557
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x1717575717175757171757571717575717175757171757571717575717175757
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x1517155715171557151715571517155715171557151715571517155715171557
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x1313575717175757131357571717575713135757171757571313575717175757
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_87 : Nat := 0xff00ff0000000000ff00ff
def goal_87 : Nat := 0x1515575715155757171757571717575715155757151557571717575717175757
def roots_87 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0x1111555555557777333377777777777711115555555577773333777777777777
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x1157115715571557115711571557155711571157155715571157115715571557
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x1113115715171557111311571517155711131157151715571113115715171557
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x1515155715151557151715571517155715151557151515571517155715171557
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0x1111555515155757131357571717575711115555151557571313575717175757
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x1155115515571557115711571557155711551155155715571157115715571557
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0x1111115555555577113311775577557711111155555555771133117755775577
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x1111115515151557111311571517155711111155151515571113115715171557
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_15
def pairsG : List (Nat × Nat) := [(3, 1), (5, 1), (9, 1), (3, 2), (5, 4), (7, 6), (14, 6), (9, 8), (11, 10), (14, 10), (13, 12), (14, 12)]
def r1sG : List Nat := [3, 5, 9, 3, 5, 7, 14, 9, 11, 14, 13, 14]
def r2sG : List Nat := [1, 1, 1, 2, 4, 6, 6, 8, 10, 10, 12, 12]
def mpG : Nat := 0xfff
def pool6G : List Nat := [7726763671809]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 4 => 3
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd5ebc12657e3d3b016bd3049
  | 5, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555ff00f0f0ccccaaaa00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x8d548d146884
  | 5, 0, 0 => 0x8d14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa40fc4e72b695bf03b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff8f80c7036800707f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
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

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_15 == dom_15) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 6 := by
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

theorem low_15 : Lower dom_15 roots_15 goal_15 6 := S_15.noCircuit

namespace S_23
def pairsG : List (Nat × Nat) := [(3, 1), (5, 1), (3, 2), (5, 4), (7, 6), (22, 6), (19, 17), (21, 17), (19, 18), (22, 18), (21, 20), (22, 20)]
def r1sG : List Nat := [3, 5, 3, 5, 7, 22, 19, 21, 19, 22, 21, 22]
def r2sG : List Nat := [1, 1, 2, 4, 6, 6, 17, 17, 18, 18, 20, 20]
def mpG : Nat := 0xfff
def pool6G : List Nat := [7726763671809]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 3 => 1
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd5a09727
  | 4, 0 => 0xb98739f58a1670c087f6a35c5f451fac435130c2279066a0
  | 5, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550055f000000000ffff00aaf000f0f000a0cc00ccaa00aa
  | 0, 1 => 0xf000fff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x831048109483174361043105443104
  | 5, 0, 0 => 0x83104
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa20ea001ffffebaebab755df
  | 0, 1 => 0x145fe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf3cc0003ffc3c38c003340c3
  | 0, 1 => 0x3c7fc0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 6 := by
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

theorem low_23 : Lower dom_23 roots_23 goal_23 6 := S_23.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 1), (5, 1), (9, 1), (3, 2), (5, 4), (7, 6), (14, 6), (22, 6), (9, 8), (11, 10), (14, 10), (13, 12), (14, 12), (19, 17), (21, 17), (25, 17), (19, 18), (22, 18), (21, 20), (22, 20), (25, 24), (27, 26), (30, 26), (29, 28), (30, 28)]
def r1sG : List Nat := [3, 5, 9, 3, 5, 7, 14, 22, 9, 11, 14, 13, 14, 19, 21, 25, 19, 22, 21, 22, 25, 27, 30, 29, 30]
def r2sG : List Nat := [1, 1, 1, 2, 4, 6, 6, 6, 8, 10, 10, 12, 12, 17, 17, 17, 18, 18, 20, 20, 24, 26, 26, 28, 28]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [29803231117569]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 14
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x7a35eb4c
  | 5, 0 => 0xcd39c9f0a7a7eaf98f7434a47f482aa15877a65c52b9fb644f673110474ce82a466d415d4538f1983759a6f010de97a0031214e2007e8751
  | 6, 0 => 0xc3e14ac6b762f0af974979bd599be9b2564c9356202fbf5614e17f6b0d59fc0a0ab33ff3
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33333333ffffaaaaff00ff0055555555fff0ffa0f0f0f0f0ccccccccaaaaaaaa
  | 0, 1 => 0xc0c0c0c0f0f0a0a0e0e0e0e00f0f0f0ff8f8f8f8ffff0000ff88ff88ffff3333
  | 0, 2 => 0xffffa0a0eeeeeeee8888888800005555fcfcfcfc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x14501d8b42882054144102a8a29c94a20822aa2c1e055142462944e0815456840a62840c55156102a922081505100ea6288245
  | 6, 0, 0 => 0x145105e0651441011945808206028a10315451040c65144104980a28824551453081806288205
  | 7, 0, 0 => 0xa288205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x4a648b7ffaeffe13e894a14c0ff6ffb73973cad66dd2b5eb3f
  | 0, 1 => 0xa50a7073922cb9cb9e431a30df7bf7dfff8203e37edbffe996
  | 0, 2 => 0x1ffe8b2ffffff88488a4002881ef7efb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xce7c8bfff801fe03e01ff1ff8fe0f8063063c0c60dd000e007
  | 0, 1 => 0x7063000000001c073e70fc60c787ff8003e03e01fff917
  | 0, 2 => 0x1ffe00031f3778000000003ff1ef1ef8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 21 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 21 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 21 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 21 then wireAt i else 0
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
  | 5 => 18
  | 6 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf1bb96bbe18e80b7e05b7550d759c815d62d35d8b6fdc2d3a9e72701a72ba3f5a23928b76e13755c584d6a3b5553cb3b3f47ba243676010229590b1527b9bfe12515df971f16380d
  | 6, 0 => 0xfbf04f5dea902df2d5d7a2ceceef2316b98e8086b41bdfa3aacb8ff0a78f08148fd54a8762f72036569c8b9034b0cb8f338dc3b71f16380d1e29e5df09e2bbbd090d6eb4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2101000000210102100c1101000000210006100000010a10000000c1101000000a10102100061000a10100001
  | 6, 0 => 0x100001000010000100000000000000100000000000000000001000010000000001000000000100001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 8 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 8 := S_31.noCircuit

theorem low_55 : Lower dom_55 roots_55 goal_55 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00000000, 18, 50)] (by decide +kernel) (by decide +kernel) low_23

namespace S_87
def pairsG : List (Nat × Nat) := [(3, 1), (5, 1), (3, 2), (5, 4), (7, 6), (22, 6), (19, 17), (21, 17), (81, 17), (19, 18), (22, 18), (21, 20), (22, 20), (67, 65), (69, 65), (81, 65), (67, 66), (69, 68), (71, 70), (86, 70), (81, 80), (83, 82), (86, 82), (85, 84), (86, 84)]
def r1sG : List Nat := [3, 5, 3, 5, 7, 22, 19, 21, 81, 19, 22, 21, 22, 67, 69, 81, 67, 69, 71, 86, 81, 83, 86, 85, 86]
def r2sG : List Nat := [1, 1, 2, 4, 6, 6, 17, 17, 17, 18, 18, 20, 20, 65, 65, 65, 66, 68, 70, 70, 80, 82, 82, 84, 84]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [78371459498241]
def xsM : List Nat := roots_87.map (· &&& dom_87)
def goalM : Nat := goal_87 &&& dom_87
def NN : Nat → Nat
  | 4 => 9
  | 5 => 30
  | 6 => 15
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf4ed1300d37582a7bca369f3af3562957f23dd8e535ad7974397a5cb2617a49e20657a31
  | 5, 0 => 0xf408721ecfdb98b7cf6c4c85bbc6ac09ad6d27e491c5a4079070518a8f6036fa8d02b79978c2ca0a757aa16b69e690da692f84155b8d0fea54dfac7744387429443406d9442495884388a981426744fd37b51d18375fab4a26bc484826b872fc26b405ac1f9f852817f687130f4dd8ba0ef3c0d9013695bc
  | 6, 0 => 0xea29ef51dfeb210ebc643a82a0a83da6979983d0900105588ce690a68a2ade0878b6612b5f3c5e635470604536f05f1836deac4f30bb641829e2fd2e
  | 7, 0 => 0xa038f174
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000000000005500000f000f00000000000f000fff00000000000000cc00005500550000000000550055ff00000000000000fc0000f000f00000000000f000f0cc00cc0000000000cc00ccaa00aa0000000000aa00aa
  | 0, 1 => 0xc800c80000000000c800c8ff00ff00000000000000000000000000000000330033ff00000000000000c00000ff00000000000000ff0000aa00aa0000000000a800a80000ff00000000003300ff3300330000000000330033
  | 0, 2 => 0xff00000000000000ffff00cc0000000000ff00cccc00000000000000cc0000ff00ff0000000000cc00ccfc00fc0000000000fc00fcc000c00000000000c000c0ff00000000000000f00000cc00880000000000cc0088
  | 0, 3 => 0xff00ff0000000000fc00fcff00ff0000000000f000f0ff00ff0000000000a000a0ff00ff0000000000550055ff00ff0000000000f00000fa00fa0000000000fa00faa000a00000000000a000a0f800f80000000000f800f8
  | 0, 4 => 0xff00f00000000000ff00f0ff00aa0000000000ff00aaaa00000000000000aa0000ff00ff00000000000000ffaa00aa0000000000880088ff00a00000000000ff00a0ff00ff0000000000c000c0fa00000000000000fa0000
  | 0, 5 => 0xf000000000000000f00000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x8130042c204a40810074081009408500840811074045006408114440c20404
  | 5, 0, 0 => 0x40197394b50100652c0206394b08170452c26c1014b68164e52d804039420445ce5582540394b09404452c2108394b4d200e52c2441014b09000e52c23c0394b08100d5
  | 5, 0, 1 => 0x982065394204091752c2040914b08102352c2040715e09104050940405d400811404882040394b0818405802040394b7c204052de040194b08101d5
  | 6, 0, 0 => 0x2c205200e62c204094e62c20405ce60020405ce52c204010e600b09404052c204064e62c204020e62d308100e62da08100e600b04018e500b08110e52c2a0100e698b08100e69cb08100e6
  | 7, 0, 0 => 0xb08100e5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 88 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc4a900c68d17f12ec1481420fc4ff073972eada6ceab7ebdf
  | 0, 1 => 0xb69b3afff8400001115f89520fc4ff02dfaf7c0ed13e92c98a
  | 0, 2 => 0x3b00fff6ffd6d02cc1fff775f7bf7fd3050c3f13b416d3675
  | 0, 3 => 0xffffffffff6ebffd335fff520fffed07fffffd0c9135ef7eff
  | 0, 4 => 0xff6ffd7fffffd611781ffe11f5bf1aaffb7febffea61f89fe0
  | 0, 5 => 0x1c81ca0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80f001c79f1fe00c01ff1e3cf80f0063860e0da0c6800e1c3
  | 0, 1 => 0x600187ff8000003397f00000f80fe000380001ff3ff92f9cb
  | 0, 2 => 0x7f01fff47fd0c00c01ffe634f78f1e03000c3e03000600600
  | 0, 3 => 0xffff1e7ffe0e3ffc001fffe3cfffc0063be7ec0000018e1838
  | 0, 4 => 0xff0ffc7c3ff0c000381ffe03f0070007c07f03ffc0618019c0
  | 0, 5 => 0x1801800
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 41 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 41 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 41 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 41 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 2
  | 5 => 18
  | 6 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x8f6036fa2fa99e62
  | 5, 0 => 0xefe79f9ddcc0002acfb532afb8c8f5e1a038f174908822c98e091d19837d554e7308219c65fd5421511729c0292999ad2280d46f18ed404111f440d411d52ed10a49318504ae2bac
  | 6, 0 => 0xdc50b3f8cf45e67da2dd7e3da038f17470deff6f5d1ca9f85399b0cd5011dc7d2e4fde102211883d10ccfb58
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x62080410c1200
  | 5, 0 => 0xe1000001c2000000840000000000000a100000000000002840000010800000210000182200000000000007080000061000018820000018400000000000000000
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_23 roots_23 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_87 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_87 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_87 == dom_87) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_87 goalM u ys) : RunD dom_87 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_87 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 30 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 30 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_87 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_87 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_87 roots_87 goal_87 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_87 goal_87 := by
    have h0 : isConstB dom_87 goal_87 = false := by decide +kernel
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

end S_87

theorem low_87 : Lower dom_87 roots_87 goal_87 8 := S_87.noCircuit

namespace S_115
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (19, 17), (81, 17), (19, 18), (50, 18), (35, 33), (97, 33), (35, 34), (50, 34), (50, 48), (51, 49), (113, 49), (67, 65), (81, 65), (97, 65), (67, 66), (81, 80), (83, 82), (114, 82), (97, 96), (99, 98), (114, 98), (113, 112), (114, 112)]
def r1sG : List Nat := [3, 3, 19, 81, 19, 50, 35, 97, 35, 50, 50, 51, 113, 67, 81, 97, 67, 81, 83, 114, 97, 99, 114, 113, 114]
def r2sG : List Nat := [1, 2, 17, 17, 18, 18, 33, 33, 34, 34, 48, 49, 49, 65, 65, 65, 66, 80, 82, 82, 96, 98, 98, 112, 112]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [56294992052481]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf39f0d69
  | 5, 0 => 0xfe3fc28edb51fd8ed568ac5acbe5cc3dc3829f77796922923e6b0387
  | 6, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f00000000f000f00000000000f000fa000a000a000a000a000a000a000af000f000f000f0000000000000000f000f00000000000f000f00000000f0000000f0000000f0000000f0000c000c000c000c000c000c000c000ca000a000a000a0008000800080008
  | 0, 1 => 0xa000a000a000a00000000000000003000300030003000300030003000350005000500050005000500050005f000f000f000f000c000c000c000c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x3215b5325a45321945328155732155215645321545
  | 6, 0, 0 => 0x321545
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 116 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7bb81d807d6ff3bffff088fc4ff073978f2da5eeeb7f9df
  | 0, 1 => 0x5bf84424b4222900c41ffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff83f80fc01f19bffe000f80fe063870f0da066400e000
  | 0, 1 => 0x700064bf337fe0e65ffe332
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_115 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_115 == dom_115) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_115 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_115 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_115 roots_115 goal_115 7 := by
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

theorem low_115 : Lower dom_115 roots_115 goal_115 7 := S_115.noCircuit

def isoMv_47 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_47 : Lower dom_47 roots_47 goal_47 8 :=
  lower_iso isoMv_47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

theorem low_63 : Lower dom_63 roots_63 goal_63 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000ffff0000, 6, 22)] (by decide +kernel) (by decide +kernel) low_47

namespace S_95
def pairsG : List (Nat × Nat) := [(3, 1), (5, 1), (9, 1), (3, 2), (5, 4), (7, 6), (14, 6), (22, 6), (9, 8), (11, 10), (14, 10), (13, 12), (14, 12), (19, 17), (21, 17), (25, 17), (81, 17), (19, 18), (22, 18), (21, 20), (22, 20), (25, 24), (27, 26), (30, 26), (29, 28), (30, 28), (67, 65), (69, 65), (73, 65), (81, 65), (67, 66), (69, 68), (71, 70), (78, 70), (86, 70), (73, 72), (75, 74), (78, 74), (77, 76), (78, 76), (81, 80), (83, 82), (86, 82), (85, 84), (86, 84), (89, 88), (91, 90), (94, 90), (93, 92), (94, 92)]
def r1sG : List Nat := [3, 5, 9, 3, 5, 7, 14, 22, 9, 11, 14, 13, 14, 19, 21, 25, 81, 19, 22, 21, 22, 25, 27, 30, 29, 30, 67, 69, 73, 81, 67, 69, 71, 78, 86, 73, 75, 78, 77, 78, 81, 83, 86, 85, 86, 89, 91, 94, 93, 94]
def r2sG : List Nat := [1, 1, 1, 2, 4, 6, 6, 6, 8, 10, 10, 12, 12, 17, 17, 17, 17, 18, 18, 20, 20, 24, 26, 26, 28, 28, 65, 65, 65, 65, 66, 68, 70, 70, 70, 72, 74, 74, 76, 76, 80, 82, 82, 84, 84, 88, 90, 90, 92, 92]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [100447926944001]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 4 => 39
  | 5 => 77
  | 6 => 191
  | 7 => 115
  | 8 => 12
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe6134b02bce7ef55af5645c3ad41e140ac1630d89fb037ae9ec3af389d363dac90276317837bd18b72c0a91e6bb680566a08042267f3fdfc59a7320d570cafdf5642cef653cf6b4850fc57df463ec4aa4416ae9e4411d9cb3d1f0acb3413c18b335591053346819d2d81f5172a6c1ce0263ef839256bd7152292b5261b69d1791aaf8fc21aa241f314763e1813b63f6a125db2860c58d9e2062495d8
  | 5, 0 => 0xb1cdf7b8b0871b05ad50dd4fac53abf5a5fe5709a4be4bdda1b427099b027f9899c1cb9c9410f60c8ed1e1b38c99723d7be8ae0e7b5b280376422ee172fea4ce70de23f16ed215426cde3df46c6b5dd36709081c63971d485662f8f1554dcd8e50a709a54ee831b34a7062c5488fc32845810e51429f7ce8413d24c03e970e633e82abba3dfedec73461f371334b509632da85642ed399422e6d16252baeb8d62864f8b5284c6ff227f54f1b273c523126977f8e2625141323af82f021d1b1ba1d61bbd01d0331fe18988af517a2f7e416fb792f160feddf12f6227411e6762410ef07570cb7dcd30a10fb1b0669dfca0516664504306b520412021b01a6c2b9
  | 5, 1 => 0xfffd8778f5e8a155efce70cce980a9acdc0c354fd6c33c9ed2a2a017cf110604ce0159b4cc66273abcbd75f6b6a5c58eb3c830b7
  | 6, 0 => 0x35eac25c356090a5349b308a32eaff823231b9b032071c532f7d52832e4499f92dddd3982ce2e2122b4a349d2a61808a28e2f3b628193025267fc91824d0929b2467dfac23823642219eee9b21697cec1fa07d9c1eebada91ec132e71e7cc1a41df24c191db71ef21daaf7f61d549dfc1cbf52721aac188e1a6db6741a1113e919e6349b19c9501c19aee73419706a9a18b36239181ca34515af152815a0a3511515fcf813ab57531367fd081135c63010c079e2106f84150fe9ee6b0fd5700d0c8f60a70c86720d0bedfaab0955abaf091c6f41089554bb0757c17a065f338e063563700624ac1604d550b60481cd0a038076bb02eaf1f90051bf27001aa29b
  | 6, 1 => 0x7299f3ae71d085746f6e5ddf6ddbbd746c429ff96bcc1b1b6a0a308369f0954d69e4ddc369bf3f9b67949f6066aedac66629860565f4d8d9650d109c64a5544b6478dca664773b5763dd58df613ea6e8612ba7fe60a46ee25eb7247f5c0f55da5c01bfb55b9607355ae13d3959ebea3259af24dd598986b55836f9ce57177eff56c6c01355c98eb9506b8e7d4f724ba84e6c64b64cff6def4c4d8dd84af88df04a5f579d4a5634fc495903a248f0eace47199515450054ea42763d7f4253933d40357cb33ff24e5d3f384b593d37959a3cc3c7533c7576553af450e73a0ca35239f2a614392c03e738fdc61e38dfdcce389a817f3836b0e036f8679736cf5e8d
  | 6, 2 => 0xfef02400fbac2673f0a7a8d2e2a79ec3e0f2ae5fd39697c6d32505efcf57c054cf547898ce99c9a2c8b511b9c8605e4ac56e7d09c543e76dc31de863bf9e3746beda9456ba4ca603b89834f3b8302b15b6076b14b1a7804db0897165ad36f929ad23943dab7217faa91b6534a85df916a85ca048a75f2a38a710f7b9a52450daa0e36350a0463ac19ad2295f9aabdc8399dd60fd9975571f9581607a952935689331073391b378818db070698ad027e38ab4ad32888b59d687ce7a0f83b1cca582fb4e4d82982cd582968801810e57fe7e91016f7cb147827c4c1c387ac0183e7869ca667766b64b769a76487581940974c2a4ec748462af7456f526
  | 7, 0 => 0x5ececfb75c43cfa75c01bfb55a059edc574253cc53b5c66e52ead605518f7ded50747d174f999d244c4c7ffa49fb344e492052cf42f0cef842d5407041e99aec3fad44e53d2e166a3b9bd3cc386d1a45386a8eda37c426563780d5a235eac25c351b470f31d7bcfc31b484302fe65fb92f003c33281d78b0276bf29426c5704b25c83ef124675ead2435fb02229309582247231220f270ef1912535017c56feb169cc22d160eed0415db4d2015a76f261481e5d813f27ec20f714b620f114c8d0da4b7a20c3db0a10b817cc60b7766c70b314bd10a612d8f08baf2e3076b4d0c06d3e9d006bfde4606b4bd8a0211eb80011e2fd6011093880091e9c00032e6cf
  | 7, 1 => 0xfa69a470f5e2a664f134a5beec7677dbe4c87fc0debf1fdcdd5a738fd9667cead6b9b840d18a09cace2fc4a8c7f93595baaba8f4b9fecf25b8a236eab5315adcb45de1d4b1fd89f4b027bc69af94b0f9a8761c03a7c2754fa2aa32e5a0c8261d9aabdc839a1d8b9699f5fd2e95756ef6914c46aa90abafd68e2d03098766cf1985ceb75c823f4bfe7ed96d577df908f9781e93b573558dd272f21ec07229b6697040ad296fc089746d9e89756ca457a06c828c636c2198f9693e95a867db26c5651c96d764931534607ee931
  | 8, 0 => 0xb6d73b30981c673a91cea01a8d056f3f681b177264d78d5f39b48ded305b944b2de53b5d263adc022045feb61a9ed4b0
  | 9, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffff0000000000ff55ff00555555550000000055555555ffffff0000000000ffccff00c8c8c8c800000000c8c8c8c8ffffff0000000000fffcff00f0f0f0f000000000f0f0f0f0aaaaaaaa00000000aaaaaaaa333333330000000033333333
  | 0, 1 => 0xff00000000000f00ffffffff0000000000ff44ff00ffffff0000000000fff0ff00fafafafa00000000fafafafacccccccc00000000cccccccca0a0a0a000000000a0a0a0a0cccccc8800000000cccccc88ffffff0000000000ffc0ff00
  | 0, 2 => 0xfcfcfcfc00000000fcfcfcfcc0c0c0c000000000c0c0c0c0000000ff0000000000aa00fff0f0f0a000000000f0e0f0a0ffffff8800000000ffccff88ffffff0000000000fff5ff00ffffff0000000000fff8ff00f8f8f8f800000000f8f8f8f8
  | 0, 3 => 0xaaaaaa0000000000aaa0aa00ffffff8800000000fff0ff80ffffffcc00000000fffcffcccccccc0000000000ccc0cc00eeeeee0000000000eeccee00e0e0e0e000000000e0e0e0e00f0f0f0f000000000f0f0f0fffffffa000000000ffecffa0
  | 0, 4 => 0xfafafaf000000000faf8faf0f0f0f0f000000000e0e0e0e0eeeeee0000000000eee0ee00ffffff0000000000ffc8ff00000000ff00000000003300ffecececec00000000ececececfafafaf000000000faf0faf0ffffffaa00000000fffaffaa
  | 0, 5 => 0xff88ff8800000000ff88ff88eeeeeeee00000000eeeeeeeeff00ff0000000000ff00ff00c3c3c3c300000000c3c3c3c3ffff000000000000ffff0000ffa8ffa800000000ffa8ffa8eaeaeaea00000000eaeaeaeaffffffff0000000000000000
  | 0, 6 => 0xffffffff00000000fcfcfcfcfffffff000000000fffcfff0ffffffff0000000055555555ffff00000000000055550000ffff00000000000044440000ffff000000000000cccc0000ffff000000000000fcfc0000ffff888800000000f0f08080
  | 0, 7 => 0xffff000000000000c0c000005a5a5a5a000000005a5a5a5affa0ffa000000000ffa0ffa0ffffffff00000000c0c0c0c0ffff000000000000f5f50000ffff000000000000f0f00000888888880000000088888888ffffffff00000000f0f0f0f0
  | 0, 8 => 0xcccccccc00000000c8c8c8c8ffffa0a000000000ffffa0a0ffffff8800000000ffffff88ffffffff00000000ff88ff88000000000000000033333333999999990000000099999999ffffffff00000000ccccccccffffa0a000000000f0f0a0a0
  | 0, 9 => 0xffff000000000000c8c80000ffffa0a000000000ececa0a0aaaaaaaa0000000088888888f0f0f0f000000000c0c0c0c0fffffff000000000fff0fff0cccccc0000000000cccccc00ffff000000000000ecec0000ffffffff00000000fafafafa
  | 0, 10 => 0x5f5f5f5f000000005f5f5f5fffffffff00000000eeeeeeee00000000000000000f0f0f0fffffffff00000000ecececec3c3c3c3c000000003c3c3c3ca8a8a8a800000000a8a8a8a8aaaaaa0000000000aa88aa00e8e8e8e800000000e8e8e8e8
  | 0, 11 => 0xffff000000000000fffff0f0f0f000000000f3f3f3f3ffffffff00000000444444440000eeee000000000000eeeefffff0f000000000ccccc0c0eeee000000000000eeee0000fafafafa00000000f8f8f8f8ffffaaaa00000000f0f0a0a0
  | 0, 12 => 0xffffffff00000000cccc8888ffffffff00000000ddddddddffff888800000000ffff8888eeeeeeee00000000e0e0e0e0ffffffff00000000ffa0ffa0ffffffff0000000088888888f3f3f3f300000000f3f3f3f3303030300000000030303030
  | 0, 13 => 0x70707070000000007070707fafa000000000000fafa0000ccccc8c800000000ccccc8c8323232320000000032323232aaaaaaaa00000000a0a0a0a0ffffffff0000000080808080ffffffff00000000e0e0e0e0ff30ff3000000000ff30ff30
  | 0, 14 => 0xaaaaaaaa0000000080808080007700770000000000770077ffff303000000000ffff3030ffffffff000000000c0c0c0c000000000000000077777777555555550000000077777777ffffffff00000000f5f5f5f5cccccccc00000000c0c0c0c0
  | 0, 15 => 0xffffffff0000000030303030ffff000000000000ffff0f0fffffffff0000000000003333707070700000000070707070ffff808000000000ffff8080ffffffff00000000f0f0c0c0ffffffff00000000a0a0a0a0ffff0c0c00000000ffff0c0c
  | 1, 0 => 0xcfcf000000000000cfcf0000b3b3b3b300000000b3b3b3b3ffffaaaa00000000ffffaaaaaaaa888800000000aaaa8888afafafaf00000000afafafaf0a0a0a0a000000000a0a0a0a000000000000000022222222000077770000000000007777
  | 1, 1 => 0xffffffff0000000000005555f1f1f1f100000000f1f1f1f1ffccff8800000000ffccff883333333300000000303030303f3f3f3f000000003f3f3f3f111111110000000011111111ff11ff1100000000ff11ff11ffffffff00000000a8a8a8a8
  | 1, 2 => 0xffff050500000000ffff0505fffff0f000000000fffff0f0f0f0a0a000000000f0f0a0a0000000000000000003030303ffffffff00000000f8f8f8f8ffffffff0000000011111111ffffffa000000000ffffffa00000ffff000000000000cccc
  | 1, 3 => 0x3030303000000000303030300000000000000003f3f3f3ff5f5f5f500000000f5f5f5f55050505000000000505050501f1f1f1f000000001f1f1f1fff80ff8000000000ff80ff80aaaaaaaa00000000a8a8a8a8ffffa8a800000000ffffa8a8
  | 1, 4 => 0xfffffafa00000000fffffafaf0f0c0c000000000f0f0c0c0ffff0f0f00000000ffff0f0f0c0c0c0c000000000c0c0c0cdddddddd00000000dddddddd444444440000000044444444050505050000000005050505777777770000000077777777
  | 1, 5 => 0xffffffff00000000ffffcccc000055550000000000005555fefefefe00000000fefefefefffffcfc00000000fffffcfcffffcccc00000000ffffcccc00000f0f0000000000000f0fbbbbbbbb00000000bbbbbbbb222222220000000022222222
  | 1, 6 => 0xffffc0c000000000ffffc0c0cccc888800000000cccc8888ffff555500000000ffff5555808080800000000080808080
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x18020b0140d1716014020b0615405140b01413020b0140d100b01412020b06411100b0140201000f40e020b0640d0c0b0a4050209014080201004070206004050204014030201004
  | 4, 0, 1 => 0x50c0b0a402250b014240204014020b062340d02220140d210b0140d0b0619420020b1f41e020b0140702010041d021c0140501001940d0206004021b0b014051a0b0140b01190f4
  | 4, 0, 2 => 0x2b2a2928408171601403171601408020b06405270b01403020b06405260b014
  | 5, 0, 0 => 0xd020b01065200d020b0150d020b011953605020b0152d3201001952d17311601507020b013552d0201340052d020b06335000502010042d1a0b320152d31020b0652d02300b0152b2f102e2852b2d2c0128505020b010a5
  | 5, 0, 1 => 0x5020b1601502410b0123505022e0b0152d02400b0152d023f010050d020b0100500050b011942b2d0b3e2850537020b0153d023a0b01508020b3c0152d3b020b0652d023a2e3950d38020b065000d020b0640337020b015
  | 5, 0, 2 => 0x2d0222490152d100b320152d3102010050317020b0150d48020b0152d023a47015462d0c222850d020b010f54544020b0152b2f1a0128505020b014352d3a1a0b01508020b160152b2d02422850d020b1c0152b2a1601285
  | 5, 0, 3 => 0xd022e0b0152d0b32061952d103a0b0152f023a0b01505020b014d52b3d290b2852d0c3a0b0a505020b4c0154b0d020b015050241010052d0232060050d3802010052d17321601505020b4a01505020b013950517020b015
  | 5, 0, 4 => 0x2b2d01532852b2d29522850007020b06407020b010652d17163f01505020b015152b2d500128507020b350652d0206340052d020b3f0652d02044f01500020b012342d024e0b015
  | 6, 0, 0 => 0x2b2d0241060062b2d020b065d62d020b015c2862b2d020b5b0162d5a0b0119286462d02410b0162b2d3702010062b2d59020b0162b2d02580b0162d023a0b010a62b2d0c0b572862d020b32160162b2d02560b4d62b2d381a0b0162b2d0201005562b2d025422016
  | 6, 0, 1 => 0x2b68020b012862b3d022201286652f020b012862b2d020b670162b2d02660b016652d020b062862b2d02640b0162b633d020b0162b2d022e623962d38023a010062b2d610160286002d023a010052d1a0b015f2862d020b32014362b2d5e020b0162b2d380100196
  | 6, 0, 2 => 0x2b2d2201192862b2d026d012862b2d0b3c011962b2d0b01621962b2d02016c2862b2d0c020b6b62d5a1a0b012862b2d020b4d0662b2d3802470162b2d020b016a62d0100195f2862b2d1a01392862d020b35065f6652d100b012862b2d02690b0162b2d171a01286
  | 6, 0, 3 => 0x2b2d1a0b012862d383a0b011962b2d0b0119746002d3a0b011952b2d020b017362b2d0222410162b2d020b017262b2d410b061962d6e020b062862d37023a0b0162d024101005f62b2d71020b0662b2d370b4c0162d023a0b700162b2d0b016f2862d0c6e0b0a286
  | 6, 0, 4 => 0x2b2d102e012862d38020b065f62b2f022e012862d020b014d5f62b2d027a0b0162b680201002862b2d020b790662b2d221a01286782d0b01192862b2d02016b0062d17020b320162d023a2e0b0162b2d020b017762b3d0201002862b020b0176286752d020b01286
  | 6, 0, 5 => 0x2b2d100b062862b2f020b062862b2d020b015d62b2d020b017f62b2d1601522862d410b01195f67e2d38020b0162d02560b320162b2d020b017d62b2d1016012862b2f0216012862b2d1729012862d020b3c3f0162b2d0b017c2862b2d0401192867b2d020b01286
  | 6, 0, 6 => 0x2b2d023506006852d020b842862b2d1716062862b2d0b83822862d020b32011962d020b01355f62d023a0b016b62b2d0c380b0a6652d020b012862b2d020b018162b2d0b016b1962b3d0b01192862d020b01795f6462d020b017962b2d2e39192862d020b0180286
  | 6, 0, 7 => 0x2b2d020b018c62b2d17018b2862b2d02398a2862b2d2e1a39286002d020b320652b89020b01286000d38020b0152b2d020b018862d0c0b0a5f286462d0c0b0a28600000d020b0142b2f38020b0162d870b01192862d020b32010662b2d0286012862d020b163f016
  | 6, 0, 8 => 0x462d38020b0162b2d0222017962d1716015f2862b2d290b0a2867e2d020b01556652d0201002862d02410b019062b2d020b018f62d023a0b013962b2d8e0b012862d020b32010062b8d020b012862d100b015f2862b2d1738160162f020b015f2862b2d691a0b016
  | 6, 0, 9 => 0x2d020b01063462b2d37020b066652d0b01192862b2f020b016262b2d100b012862b2d020b065562b2d020b3c0662d0206005f2862b2d0201008c62b2d0c220a2862b2d93020b0162b2d020b01926913d020b012862d020b35063462d3731020b0162b2d1a410b016
  | 6, 0, 10 => 0x2d37020b015f6982d020b012862b2d0204062862d020b01555f62d020b3c015f62d6e0b0119286972d020b012862b2d3717160162d38023a0b0662b2d380222016002d020b063452b2d173c160162b2d020135006962d950b012862b2d020b019462b2d0c0b52286
  | 6, 0, 11 => 0x2b2d0600192862b2a020b012862d0c023a0b0162b3d38020b0162b2d38022e3962b2d16019f2862d1731020b0162b2d020b019e62b2d9d0b9c2862d020b01353462b3d0c0b0a2862b2d0b019b2862b9a020b012862b2d020b019962b2d0b0179196
  | 7, 0, 0 => 0x2b2d022e01392872b2d0b0119a42872b2d020b01522872b2d02a30b062872d020b16015f2872b2d17022e01287002d02410b015f62b2d10020b01287002b2d020b014362b2d020b01a2287962b2d38020b0172b2d020b01a12872b2d020b01a02872d022e0b015f2872b2d0c0201002872b2d0c020401287
  | 7, 0, 1 => 0x2b2f020b0139287a72b2d020b012872b2d020b39062872b2d02a60b012872b2d0c0b01192872b2d17020b062872b2d38020b016b72b2d02160139287002b2d020b016b62b2d02010a002872b2d61020b01287002b3d020b012862b2d17021601287002b2d022e39286a52b2d020b012872d022e5a0b01287
  | 7, 0, 2 => 0x2d17020b015f287852b2d0201002872b2d020b01350672b2d9d020b012872b2d610201002872b2d0b010a19287002d02410b32016002b2d1a0b012862b2d38020b013972b2d1738020b0172b2d020b3c160172b2d0c02410b0172b2d020ba9012872b2d020b01842872b2d020b01a82872b2d100b0139287
  | 7, 0, 3 => 0x2b2d38020b01067962b2d02010028700652d020b012862b2d38020b01197ac2b2d020b01287a52b2d0b01192872b2d021601002872b2d02a90100287002b2d024101006ab2b2d020b062872b2d020b01aa2872b2d020100a82872b2d020b06192872d020b01395f287002b2d010019286002b2d020b35066
  | 7, 0, 4 => 0x962b2d0b01192872b2d022e410b0172b2dad020b01287002d020b065f286002b2d410b011962b2d38020b0100796852d020b012872b2d3717020b0172d020b01065f287852b2d02410b0172b2d3702410b0172b2d020b01623972d020b01195f287002b2d38020b066652b2d020b01287ab2b2d38020b017
  | 7, 0, 5 => 0x2b2d020100192872b2d4838020b017002b2d1716012862b2d021a0b012872b2d020b01b0287002b2d100b012862b2d0c020b06287af2b2d02410b0172b2d020b069c2872b2d020b01ae2872b2d020b019f2872b2d02410b014372b2d17020100287002b2d020b013562b2d02410b16017002b2d020b01796
  | 7, 0, 6 => 0x2b2d020b1606287002b2d37020b0162b2d02410b4c017002b2d020b3c016002d0201005f286852b2d020b062872b2d02290b01287462d020b010a2872b2d020b01a4287002b2d0206002862b2d02410b013972b2d022e0b392872b2d020bb2012872b2d02010600287b12b2d020b0628700002d020b32015
  | 7, 0, 7 => 0x2b2d020b018b287b12b2d020b01287b32b2d020b01287
  | 8, 0, 0 => 0x2d020b015f286002b2d020b062862b2d020b01062872b2d020b01192872b2d020b01392872b2d17020b01287962b2d020b012872b2d020b1601287002b2d02410b0162b2d022e0b01287002b2d0b0119286852b2d020b01287
  | 9, 0, 0 => 0x2b2d020b01286
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 60
  | 9 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff8cfd67f1294a6029414c0ffff8cfdeff12d6b746d636e9ffff8cfffff139ce78b9c5cf25ad67f5afacfd2948b929c916
  | 0, 1 => 0x7300880effffe33f59fc4ffff8cff77f13ffffffffffffb5add1b58dba5084189084832b5add1b58dba7fffe33f59fc4
  | 0, 2 => 0xf7bdf3f79fbee94a7029414e000007302980ef9ce78b9c5cf2ffffddfdeffb7fffe33fddfc4ffff8cfffff13def7cfde7efb
  | 0, 3 => 0x5ad60c5a72c13ffff77fddfe4ffffddfffffb6d6b602d416c0ffff8cfdeff139ce78b9c5cf218c61d18e8c37ffffbbfffff6
  | 0, 4 => 0xffffeefffffdb9ce78b9c5cf2ffff8cff77f13fffe33f7bfc400007302100efdef7cfde7efbffffeeff77fdbffffffffffff
  | 0, 5 => 0xf8bed5f8afdb7fffffffffffff83e84f827d12b5af32b595e4ffc108fff8203eafbdfeaff7fffffffffffffffffffc010000
  | 0, 6 => 0xfffffff7dfbefffffbbfffff6ffffffa545303ff0422950080ffc108a540203ff0422d72080ffc108f7d8203ff15679d40a0
  | 0, 7 => 0xffc108a540202f7be76f7b7cdfa3ee6fa37ddbfffffe9514e0ffc108e750203ff04239d408010845110888a7ffffff9d5cf2
  | 0, 8 => 0xb5add1b58dba7ff45abffe8b2ffffddfffffb7ffffffe3bf6d0000004a32458421144422229ffffffb5cdba7ff45ab9d48b2
  | 0, 9 => 0xffc108b5c8203ff45abdf68b25ad67f10c88a79ce78a9414e0ffffeeff77fdad6b602d636c0ffc108f7d8203ffffffffffff
  | 0, 10 => 0xbdef9dbdedf37ffffffffffff00000018a8c37ffffffdf7efb529433529a86d4a51cd4a6a3b5ad60c58eac13def7cfde7efb
  | 0, 11 => 0x3ef70007dff9ce78bbcddf6ffffffa54530000fbdc001f7ffff9eab5cd383ff0423ffe080fffffff7dfbefff5dff9d48b2
  | 0, 12 => 0xffffffb5c8aa7fffffed736e9ffc559fff8aa7ffffff9d5cf2fffffffa77ddbfffffc432229ef7beeef777d9084089084812
  | 0, 13 => 0x8420c0860413ff0423ffe080b5add1b58dba52948b929c9165ad67f42520cbfffffc010020ffffffe7573cbe8fa9be8df56
  | 0, 14 => 0x5ad67f00400801d04a81d4092ffd12afffa24bfffffc432209000000ef3775a94a603bcddd6ffffffe7573cad6b7469414e0
  | 0, 15 => 0xffffff425204bff0423ffe38dffffff004245b9ce68b9c5cd2ffc148fff8283ffffff9d54e0ffffff42520cbff1467ffe289
  | 1, 0 => 0xbdc108bde82012949b929c936ffd77ffffaefd6b11656be2295ad67f5afacfc63187463a30d0000004a3245800ea98001d56
  | 1, 1 => 0xffffff00451039ce78b9c5cf2fdbfd5fdaffb52948b90948125ad63f5afac7c000000000000f83e84f827d13fffffd4b6a3b
  | 1, 2 => 0xffc108fff8203ffe7abfffcf2e71162e7122c8000000208104fffffff7dfbeffffffc010000ffffeefffffd800fbdc001669
  | 1, 3 => 0x8420c08604100000016aeb1fe739e2e7173ca94a6029414c018c61d18e8c37e0fb13e09f645ad67f52da8efff55efffeabb
  | 1, 4 => 0xfffffffffffff9ca7039c54e0ffc71dfff8e34421044422209b5add1b58dba694a6029414c00000000000003bdeebbbdddd6
  | 1, 5 => 0xfffffffffdba400a200001440ffffffffffffffff7effffefbffedd9fffdba400185400030d5ad67f5afacfd2948b929c916
  | 1, 6 => 0xffe9c8fffd382d61546d622a9ffe988fffd300000100000020
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffe00ff87c03ffffc3fe1ff8fffe00f987c000007000000e0fffe00ff87c0318c7831818f000000f007801f39c8bf39f917
  | 0, 1 => 0x1ff01f83fffff803e61f00fffe00fe07c0318c7bf19f8f7318dd03181ba0000000000000318c003181803fff803e01f00
  | 0, 2 => 0xf7bdf0f787be00007000000e00001ff00783ff18c003001800fffe00f987c03fff803fe1f00fffe00fe07c0318c7831818f0
  | 0, 3 => 0x3fff803f81f00ffffd0ff87fa0c63000c00600318c0031818000007000000e039ce1f39f9c3ffff803e61f00
  | 0, 4 => 0xc631e0c6063c318c7800000e0318c003001803fff803e01f000001ff06783fcc63740c606e8c631e0c6063c3fff83ff9ff07
  | 0, 5 => 0xf83e00f807c00c6377cc7e6eff83e00f807c00210f3c21e1e7ffc000fff8003e0f803e01f000001cf007839ffffffc000000
  | 0, 6 => 0xfffffff787be3ffff83fe1ff0ffffffff87fe3ff0003fe0000ffc0003180003ff0000c60000ffc000f780003ff0003180000
  | 0, 7 => 0xffc000000000318c7bf19f8f7f83e00f807c03fffffc0000e0ffc000ff80003ff00031800000000000000003ffffff1818f0
  | 0, 8 => 0x318dd00000383ff0003ffe000fffe00ffffc03ffffffe01f00000000ce7e45f39c883381910ffffff3181ba3ff0003180000
  | 0, 9 => 0xffc0000000003ff0000c6000000000f000000318c7800000e0ffffe0fe07fc0c63000c60600ffc0003180003ffffff19f8f7
  | 0, 10 => 0xffffffffffffffffffcc7e6ef00000039f9c3ffffffcc606e8f7bc30f78786000000000000000000000000000007000000e0
  | 0, 11 => 0x3fff0007fff18c78339f9f7ffffff3181ba000377c0006effff1e03180380c60000c7e000c631efc6063c3ff003f180000
  | 0, 12 => 0xffffff3180003fffffffe1ff8ffc000fff8000c6377c0000e0fffffff807c03fffffc000000ce73efce7e7df18c083181810
  | 0, 13 => 0x39ce1f39f9c3f18000319e0003181c0318038318c0bf19f81700000f0000003fffffc000000ffffff0000383f8f883f81f10
  | 0, 14 => 0xf00000001f07fc1fe0fffff020fffe043fffffcc60608000000fffffffffffc3ffffffffffffff87fe0c637400000e0
  | 0, 15 => 0xffffffc606043ff0003ffe70fffffff000645f18c7831818f0ffc000fff8003ffffff1800e0ffffff0000003ff3043ffe608
  | 1, 0 => 0x39c00039f800339c8bf39f917ffc00ffff801c00000001e00039ce1f39f9c3c00003c01e007000000007801c00fffc001fff
  | 1, 1 => 0xffffff0007fe339cf833819f0f9be00f987c0339c8bf181810fffe3fffffc7f39c883381910fe7e20fe07c43fffffc000000
  | 1, 2 => 0xffce10fff9c23ffc783fff8f0c60000c60000000000021e107ffffffc6063c3ffffff381910fffe00ffffc0000fffc0006e8
  | 1, 3 => 0x8420f087841c000003ffff1ffffff0ff87fe318c7831818f0fffe3fffffc7fe0f803e01f0000000f0000003ff0003ffe000
  | 1, 4 => 0xfff1effffe3df1807031800e0ffce1ffff9c3cc63040c60608fffff0ff87fe0c63740c606e839ce103981c23ffffffffffff
  | 1, 5 => 0xfffffffff9ba000ffc0001ff8f7bdfff7ffbfffff7c3fffef8ffcdd0fff9ba000387c00070fce722fce7e45c00003c01e007
  | 1, 6 => 0xffc1c0fff8380c60000c60000fffff0fffffe0000000000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 180 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 180 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 180 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 180 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 4
  | 5 => 32
  | 6 => 240
  | 7 => 226
  | 8 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x67949f6033b38d3c32a9ea1b1cae15fb
  | 5, 0 => 0xef57346abd2b89d2b027bc69a7d71ebd9f66c32c9e5334189be42536952fd87b8dc88b3b873db3dd82a7dbe08261234c745b3ac16e89a92b6cbc42fb6c1351e96b216ea164ae7223495eff8d489d6e7244ce6bc0412ad891409a05e93eb28580391ce9bd2fa1723a2f7c2f3f20c955b31ee4cc971cfd4c2e0819a098059ef3bf
  | 6, 0 => 0x25b8be9824163a0b22a3bd10226ff7d62206f87921e50af921c93100218a93992045feb61fe0ac341fc5b46b1f2b0b221dd444d71d698e191d33be931c387e3a1c10b30c1bcfa8b11b9193331adc43501ac5c5e219c71baf19b31ae419502a6218dc992918d3c4001835c11d16bbabe8169cc22d12ed576f12a71f79129e070b1264796b107f1005104b43aa0f310e940ee981b80e7176650ddac6ac0d6e00040d479ca10cccf1970c4e72860b860a2f0a04f81c0990c60e081f2d1a07e28b4806a08f5d05c2e7bc058470d6054e1ac8052876f804eb9ef9045b1f6603e8e91a03e2afa903d566d7038f631903898a7e026c0890021df67100f3f9ff005d1e8d
  | 6, 1 => 0x5e5f74415e5de9955d8b8fbf5c47b2c05981826e59614cc756cb0c1a5407fcba530157a852e051b951b27b10512a3c67511aa873510b8c2f50b2138c500df0ce4f961c714ea876194dbcd0954d7c71f04cfadfec4cd9081b4cc48d5d4cad46004c598eb94c04498a4b19c2454a4efc3a4984102f490d936847ce058a4679d020445872ba43ffd9e84385207c42afee79427f83a541e99aec4182524b411ec915410ec47d40d792c93d647af13d5fa6923b7c55013ab5b88936e2cd5f36960d5e3488ca7b3408304933ce60a73158db012f2bd41a2f18252d2e7887a62de53b5d2d43d57c2bcfa79d2b27287b2ac18ac9286b7a0326e3e29326741be62618cc38
  | 6, 2 => 0x996b0ffc9960fc1d98bb9586981c673a978e1639953ff69d93cd09ce91d823d291a1ed059135e8f390c883279067858f9044caa68da978ae8c1a3c3a8ba4fcba8aaca3008a78695f8915877187cb7fb08734530686a2821985ceb75c851e052583b5f51d83aea416835c72b38256c2f8813a240c801967097e24d3867dfcec127d24834c7d02062d7bca749f7b168619771ed13376db61e776b6c75575402a2c74d3f5787442f8d272c2d0b07234d180713cc32570efcc806fbb9cb36f31ab426daba48d6cde06946c2c0eac6a5d474469a373e6693e6bfa6800cb9e66466635651e38b464b97beb64ae722363eb3ef7634f3ed4627f501661fcfb6c616ac26f
  | 6, 3 => 0xfd29a80dfa977f8af9bb783cf7e889e9f6a78cfef5e6e234f0d7dcbdf09bb569ef57346aec8cf97eeaa8e792e92da938e4c87fc0e462fae6dc319436dc0183aadb45eeb2d62ffaddd62c4d1fccfaa3e1cb298f20ca5f9d21c67ede9dc527d696c3ebd542bd65b97fbc92f95cb8405731b6d73b30b4036d79b395aaf8b28b0039b0bf87b6aff915f3ad8c53e8ace158a7acc2448eaba4c92ba8bcb06aa67f122ca6417678a6056995a3d8d91ba25921f09e9e02479bdf57429aeaaa449ac79e87
  | 7, 0 => 0x2e88f3c52e42afd62d40ea3e2cdb0d5a2c88163d2b2af3e02aed30362ac6843e2aadae242a7fc38226902afb26720a592661c30524ff472124eda7fd22bb8fd922172e602154b4822147b2fd202dbc6d1f8601721f7580731ec8a14c1ce086db1cb732851b40aeae1b105db81a3de14618baa31217fbcf32174e6b561733fc3916a42e1615a1f170148a4573146653b11448db9612f5508c12cfd515129a63661256497e114c4862113f1eed0feebe940e9a74930cab34810b97f4e70aefe1f40a63fb0d0a04aa7a0998f25108cd4ee10872ee4b084ef3d507d557050426ea1e03ad0bbb03898a7e032a8c2901a3e0d901776b380106568700cf29ab00c88a75
  | 7, 1 => 0x6e5f80a26e49b52f6db588ec6d61b8066c62edc36c476c936824fd296799bce86767c1cc65e77774628ec36b5eaae2525c9560375c40fc4b5bb31a575a1afa37591437a95777cb705683237b55d0ad9654eff27d53eb07ff53e30ad050338ef64fda7b884dd404cb4c0ba87e4bd03ee84a7aa79a48d2416947ce058a4587c39643f0258642af651b425e070d4249c68541e9521b41aabf7741154cb440122b213ff00e5c3f6bdb083eb16dc33e6c6bd73e4b3d223e3054693c809ff13c2ec9f43bfc7fb33bcb541f3b5260b639b8710639a2473c38feec0436d20b0d352057f334d9166133cb7f32328d73a3320e11ab3178bb00307215ee2f49e9902ee77eef
  | 7, 2 => 0xb6bef8e7b4aa0870b3fb2876b3a0b923b371c355b246496fb1a19a32afc39c3dac80f262ac697835abe1eb54aaa2a43aa8750437a8261669a7d05b67a6646c86a41c08bfa3ef9ce3a258f0b7a23fb249a00a1fe79dcb88ec9da1d5c39a64316998d8a4e8980424f197ed192a9707c62894b6ef5f942043d8936e38f992e6c63c91cea01a910650fa8ffeee818d056f3f8c1c8bfc8915877185d64f28833f7df882c7c05182968a33828fb82e81f5d0b5814997618040fabf7dfe8f767d4367107b83743f7a54458778d3c87e775efc72775efbcc76d255317646de6b75656fe273ee4d1b73aac67372b0b4e371c2f008719a8c9570aac3086f0f66f46ea6a739
  | 7, 3 => 0xfe541c63fe33e125facdf07cf5748c36f5332259efe662c2ed76a9d5eca1ccdae53d6a9ee51130e1e30cfa0ade494dd9dd45bceddc0183aadbd9ce0cd925130dd82f3b6dd640fc17d4eb6d6aca9cbf4ac9b7e811c9032195c6cc8c14c4a31d34c4522614c2727bd2c113c4adc1099fbcbf6890afbe8ae8f7bb6450a7bb4418e2ba018b47b8b911e8
  | 8, 0 => 0xf0660ed2efc707c4ec0b32d9e7d4b953e63e0d27dc0183aadbe94161d89c0bcfd6cbe2acccfaa3e1bf6890afb94a8c52b695d153b146d476a673dfdb98d50eed83d52acc7fb0708f755dd770635a9ce359870de04bba7375315bc6450ab1a8840837428402700567
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x31a84898036151008c02826a0a260000000c8101
  | 5, 0 => 0x6c2a2011800000000840800000000040000000002001a84890035041144c00000000c204d420451300051a82898000000018409b0a880460000000000020000001081000d41448000000000004063505130000000000010000000000a826a0a2600d9511013036c2a2011800000000840800000142040a35091300011a82898000000000008008410240600000021020000003081018d4244c0000000000040235051300
  | 6, 0 => 0x10009410480c00000000040001901203000000000100041028800000000000400000000030000c05100000d424480000070044000002851200000a8409000008120080c008a8044060000000003001aa401018000e14480000070a2400002040a20000000010818004110080c006a0a2400000280220300028031018011510080c00000000040000000003001a84890000041100800004a0824000025041200
  | 6, 1 => 0x22a0510180094104800000901440600500912000000005081800000000080000000006000000a1020001c05100000d41448000020880400005440220000000000018000602880c00071224000000000002000822890000000018408000001420600350912000002401101800000184080000000006000000000200000000010004102880c00a89004000000000002000004008180081144800000b0a24000020402203
  | 6, 2 => 0x2a0310180000000008000000000000018022030012a2010180151008800006a8804060021484200002a201100000161448000007004400000000000300000050810000000000800409004060045440203001a8289000009510080000030144060004881203001a8489000000042040c004a082406000185120000000000010000000000c0000000000000000210200102401000009410480c006a880400000180a203
  | 6, 3 => 0x1a848900000000000080000000006000185120000102401000000641480c006a10240000018022000000c8090180000000008008a8144060035480200000000000180151214800000000000600354802000010a421018000602880000a880440000018512000022a20101800d42448000000000004000000000200000000010000000000c006a1224000000000002001a8289000000000000c00000142060000000003
  | 6, 4 => 0x10201100000d4144800000000000400029052030002c489000000000000800a890840000254402030000001081000d510080c000700c40000214842000012201100000910088000007004400000285120000000000010010141480c0000210206000180a20300102401018000000000c008480440600254062000012a201000000000000c000000000400048022030002c809018000600880c00000000060004806203
  | 6, 5 => 0x18000000840800429084060003802200000a8409000000600880c00000000040000000002002a201100000000184080000000000005009120000000030810000000000800000000040025440203002a240100000d42448000000004206000000000300288809018000a24480000a880440000018022000000000001000000000080028804400002148420300024031018011501880c00a890a4000002851200
  | 6, 6 => 0x2a2011000000e018800008a900406000000000300000000018001201880c00030044000054440200001a8489000011410480c000000000000000000020001c01100000000084080042908400000000210300000000018014024480000000000040000000002001a8289000000201880c00012024060025440200000aa051018005420480c000700c40000000000020010a421000000e20480000a0922400002040a203
  | 6, 7 => 0x2a201100000000184080000000000000000000200000000018000000840800a8908400005448520000000000010000240480c0003014406005448420000000248818000000840800030144000000000000
  | 7, 0 => 0x10000000840800000000040000041100000008488180000018400000010820600000401030000003080000000000080000014206000004010300000030818000021440c0000202206000008410300000030800000000000c00002122060000006100000000000100000000000000000420000000c910000000050810000000000c00000a2200000000000000000200800000001840c0000082206000000e100
  | 7, 1 => 0x8488180000324400000000c20000000c510000000200800000000840000000a22000000006100000008488180000144400000001c20000000c110000000050800000001840c0000000004000000a10300000808818000021040c0000014206000000a10000000288800000000840c0000082206000000a1000000003080000001044000000014206000008510300000488800000000000800000142040000041103
  | 7, 2 => 0x10040c000012220000000511000000000001000001444000000102200000000000200000010818000021440c0000004200000000a10000000000010000004840c0000000000000008410000000000000000000840c000020a206000005110000000010818000000000c000000000600000000030000005081800000000000000080200000004110000000010800000000000c000010a2000000000000
  | 7, 3 => 0x3081800000184000000000004000000210000000010818000000000c0000014200000000a10300000000010000000000c00000042000000012103000002888000000008400000010a2000000051100000002008180000028400000000000600000851030000001081800000184080000000000000000e10000000000010000001840c00000a22000000006103000000000100000210400000001420600000c9100
  | 7, 4 => 0x10800000000840c0000014200000000a10000000070800000000840c00001022060000000002000000108180000008400000001420400000000020000007080000000284000000014206000000a1030000001081000000000080000122200000000210300000408800000010440c0000000004000000210300000200800000004840c0000004206000000000200000000010000021440000002022060000000002
  | 7, 5 => 0x7080000000000080000182200000000e100000000708000000144400000002420600001011030000001080000000284000000004200000000000300000408800000000840c000002420600000061030000009081800000084000000004200000000610300000000010000002840800000042000000002102000000508000000008400000000c200000000e10000000010800000004840c00000902000000002103
  | 7, 6 => 0x42080000000000080000202206000000210000000010810000040440c000002420600000c11000000007080000000000080000024206000000000000000030818000001840c000010820600000000020000000001800000384000000108200000000610000000010800000030440000000042000000101103000000708000000000000000001c200000000210300000030818000000840c00000000060000000002
  | 7, 7 => 0x40000085100
  | 8, 0 => 0x180000000000000000000000000000000000000000000000000000000000006000000000300000000010000000000c0000000006000000000000000000000000000000c0000000006000000000300000000000000000000c0000000004000000000000000000010000000000000000000000000000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_87 roots_87 8 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 2 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 3 => checkCutEntry dom_31 roots_31 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 39 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 39 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 77 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 77 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_176 : ∀ i, 176 ≤ i → i < 191 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 176 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 191 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176))))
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
private theorem z7_112 : ∀ i, 112 ≤ i → i < 115 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 112 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 115 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 12 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 0 = true)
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 10 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 10 := S_95.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(3, 1), (5, 1), (3, 2), (5, 4), (7, 6), (22, 6), (19, 17), (21, 17), (81, 17), (19, 18), (22, 18), (50, 18), (21, 20), (22, 20), (35, 33), (37, 33), (97, 33), (35, 34), (50, 34), (37, 36), (39, 38), (54, 38), (50, 48), (51, 49), (53, 49), (113, 49), (53, 52), (54, 52), (67, 65), (69, 65), (81, 65), (97, 65), (67, 66), (69, 68), (71, 70), (86, 70), (81, 80), (83, 82), (86, 82), (114, 82), (85, 84), (86, 84), (97, 96), (99, 98), (114, 98), (101, 100), (103, 102), (118, 102), (113, 112), (114, 112), (117, 116), (118, 116)]
def r1sG : List Nat := [3, 5, 3, 5, 7, 22, 19, 21, 81, 19, 22, 50, 21, 22, 35, 37, 97, 35, 50, 37, 39, 54, 50, 51, 53, 113, 53, 54, 67, 69, 81, 97, 67, 69, 71, 86, 81, 83, 86, 114, 85, 86, 97, 99, 114, 101, 103, 118, 113, 114, 117, 118]
def r2sG : List Nat := [1, 1, 2, 4, 6, 6, 17, 17, 17, 18, 18, 18, 20, 20, 33, 33, 33, 34, 34, 36, 38, 38, 48, 49, 49, 49, 52, 52, 65, 65, 65, 65, 66, 68, 70, 70, 80, 82, 82, 82, 84, 84, 96, 98, 98, 100, 102, 102, 112, 112, 116, 116]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [113693807411457]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 4 => 13
  | 5 => 113
  | 6 => 493
  | 7 => 313
  | 8 => 25
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc5e950aec12418dac03e48009ee95a7894609c2276cf779a59c9c084582ab8e035b26c9c34cbc392267ca7242451ed7c0bbc4e85
  | 5, 0 => 0x97198b7095d9f1ac92cfeb679150a44a8c0ddf958a13d97b89bb410881816e0d80d0604a8021d17c7c512ae27ae3cef37857a8317655621175934be3742cbf4a722e86ea70b5b58e6f17860b6e53cd936a8c3ca56762e5dd5ff134365dbfc31a5c3f10395974cec052210df7517449964ec31e834b62c5324a6ab57c48659b6647ac3f114774852f473e832942ba92b84175a9ea40a0caef3f7ba3d03b2215413846f6f632cd263b30ad384d2ff3b21b2a90fe7d2a129835294baef528e00af3286644d5267ca7242669cc8e21cb57231fd151091f762c9d1b39f52c18b2191513278d6f0fd0a5de0935b82c0879ffa706a4255f030fbfae012a00cb001c7a1e
  | 5, 1 => 0xfb2fbaa1f65814d8f37d3aa8f2ea0e56ecd85ca7e834f090e8202282e602d2f4dc62cecedc460b3cd7d43656d78a348ad5374e63d34c4d6bcd12d64bcb6dc6a2caf4b25dcac929b8c9fda807c88a9dc9c47bd9f2c4529f59c37f1a72c2a95e00be9d8281bc9e0c5fbba65e40ba497c47b9586610b82eb754b7eac119b5844473b5201129b4abecedb49e7399b4520278b41d79aab2ec5b55b110ca56ac10fce9a910ddada2fdb1d1a2a97872a0f3e4b19f4254af9f1b2db49c9532e99c8eba449b40cd11
  | 6, 0 => 0x1d204c0b1cc6706e1c53b9581b42e83c1b04980f1adcd2bd1a36497c1a2b274018ea216f18e237b718a181bc186e7a7b182c5a5217381408171ef249170c92ad1673d2d6160024af145cf5bd13d658361394c17d134b61e7132506641284cd8d11b6084f119092490ff6b8db0f6563220efa7a310e2d85f00d4a0f850d3aa97a0cc853320c7aa4980c47cab00c09b0e20bbc97620b8b47bb0b5bc7910ad1c1890ac2346c0ab87cb80a83aab50a44aa4c09919037089300fb088a6f410858f10d07b12371062f6e5b0609f48d05fdb229058669c90565e53d0565aa12053e58240430d177041038e003be1a6103871311028d6c85026ef918006af174004b6ba0
  | 6, 1 => 0x3cca9ed23c9b81d93c5b4e4f3c468ed33c2940673bef09253be4cdf83bd4b0c83acf43a43aa9bf3c3aa4f8e1396f661138291790380dac1436e17d9436aafd8d341a8fc03408097433aa7a0e339c0bca3231c1c53104197230dead34303446392ecdd0932eb1b2792d307ead2c799f9b2c4e857a2bb1003a2b50c8152a90fe7d2a8db8ec2a7e23e72a4ba7462933025d290e603e28df41db283ad8812797e72e2774c12a25dfae7c24a13984247b9a2d2451e8d623f610cb23e5a8622393a170238a83f623443fed2288ec3722272f2e20d9c71a2001f21f1ff745ad1fe576771fbeaa161f234cae1f1849211ec92f9d1e4dbd391dee59f81dcee5ea1d98a226
  | 6, 2 => 0x61d41a735f1fec355d66a0e25c4e2dd65b016a445ad889af5a749b965a28615b59bcbd6a582af31757c08aa85704b3be53bd9f87532d75605314c12a516b562c513dd1e550ebe12850430f93503eaa884f771c8b4f409c844f2ce0f94e478c1d4d8d7eda4d58b1684d36be974cb02eb74c79f2bf4bc0966a4b88dc884b6c3eec4b52da824ac28cc04abe68d449f5957948d4425f47f0d74c47e87d5f472b817f46ceea11466f5a3545db8537456ea836456a4c13454e118b447bd1ea447158b943a0639243604c4f432357e3429e14a84273dba84166254f413592a7402f46bd4001e6653faa3f453f63970c3f366c9a3f2aebb13ec0c7843de7ce9b3d6f48e6
  | 6, 3 => 0x83901fea817b91db7fffc08d7c6bff8a7c68e5107b81849c7a69b96a7a20641d7a00a73c79a7a33c79703135789751b878801bb978700e6277b58b2c7745778d76ff80c976c120d176677d6875f849e774e3cccd74b33eaf7489770e73e9072573e352a57367f24e732f8a3772c0e552726824ec71f79ade71da657a71211ece711748c67058efe5704db97c7026b9af6fa832846f21ac4f6ef476836e855ce56e7f92a56e4305506e3c2a7b6dd134856da069d66bef24d86b773d366afec7da6ad92cc56a9c6d3a6a4e980469d370dc68e5f2e46823de5c66ebef036634a9316606ecd565ee505f65e8e5a065a8cb73632bce8a62d80a49627153b062624e04
  | 6, 4 => 0xa1f27755a0eb1232a0a98a42a0a3119d9ff873749fad5a5c9f59e9609f4f07c59e9c9ba09d582f529c7d49669c6796779bceba689b87cdbf9b5c72a69b2de2c999ee490599cdb06e9991658d997b91ef9977f9c49910e7c898a4c6c1989b037d982c70a697bc5d0796a9d39096846dae9611fa0695f388ac9564fba3932ae051930cc6c2916ced75910c494a9105ad5990eee5dd904c834d902236ee8e38993d8e312aff8e2830d48dcf98618d9d05fb8cdebb448c1d60578b99779f8b4833e08a6282118a41d7118a2afb258965d52088a022be883dd17b8839ed508762d47d86b619a8866535d985dde6248595c5668580c9a4850cc5d784e4b7a3843628d5
  | 6, 5 => 0xbe97ee08be5dd3a0be4828d3be0027f9bd6cbd69bbc46608bb9d8bc1ba6c49ebba1ae63ab95118feb8c91b4fb8c04446b8b2caf2b86659d1b74e947ab7241aaab6f2b729b6f0f293b6973ea8b5a217d0b52521afb39fedf0b3353c2bb1e3ba11b17c92d3b158f294b0d252a5b0b3e14bb0255442afc0815daf9099fdaf3dbf50ae4fdc03ae2bf209ae2a5cd9ad3ca35aad253506ad0a0113aca190edabb826e8a9a61f7ea96126eca92703fea9034ff6a8d3ec47a84efecaa785c436a77cc79ca7737fdda7490321a6ce3834a6bdcfcba64bd610a5a73926a504d330a4d4321aa4a1c17ea4517ca1a4454b91a4262dbfa411a874a32f850da2a40bc9a1fb7417
  | 6, 6 => 0xe1f8139ee142093be0b95b46e0446a97df8b0a1ddea348b9de9183f1de70b944de2b8f97ddedcf1cddc60bdadd6e729fdce419dadc66ca49dbe88dafdbd8a993da1414e4d97aeb65d863bfd1d7279dc4d695c6f0d6745b23d67114f9d631ad4ad5340ea6d4fedf56d42fc20ad3ba80cdd31b8d80d2fd2c71d07d1d74cfe07d54cfa009c0cf0909b6cf000d1dcdf594cacdc81dc4cda1ff29cd0ebef5cc9ef522cc68751bcb4f342ec960344fc82638f4c7b9f9a9c79371cbc737c8f8c6bdb559c592ce15c4d4d179c496c202c47a3160c36298adc3614dafc294dff8c23bbe75c203131ac1fe6304c198eeedc13a6a38c0f88419c0461b04bfbab599bf357cd6
  | 6, 7 => 0xff4411fafea36a72fde155eafdd208c1fca96691fa6c6c31fa422d6cf9d7a832f917f8d7f8ebe836f8a44449f7919201f7670f21f70cac6af6fe65aff58a2c64f4a50a83f46d5024f3e61043f39da0f1f217f57cf20ba564f19b91c5f128825cf0ecb400f0b3ea4eefdc0dd6efc35216eec74c41ed03bf79ea3bbcc3ea172a4dea0584f3e98bb740e7652f15e6fb4973e68b35d4e66e9462e65540a0e5c40d0ee54bb6f3e413c79ae31628f6e28b1830e20fd467
  | 7, 0 => 0x35575137345aed4d332ed31a3273146f3156816d2e91f75f2d2aea032c7660ee2c6492d52c4f2fda2c18afd32b62c2a72a66bbe22a62c7212992d476293808ff284b994b28380d79280a68242451e8d623ba803320a1dd3e1ffb6b321ef12a161edcd1541ed0917f1e8278851e7e73001d6cd0ff1d2f51b71d28449a1c4545841b14db171b0d562b19bbeabf17eaaf8f1786905f1737ab2816f987f316e2b82216bfbe03169628ce15ac82ad1587ceaa143049bc1187bfca0f6563220e3e04a80d8b40ac0bb3c4e30b20fe950ac9f1760a83aab509abe001085ee89b07cdee1a05cfc8b4056e5461043a100c02f4351c02b7c1cb01a25af1008465ad000c0f92
  | 7, 1 => 0x6d82d35e6d6ff42e6d2c3f376cfa4a3d6ca80bac6c0037cf6bfe2a846b9ea1516b141e516a4e980469eef5506916a8ab68a91a6066ec61a265c860c0658e96d0651fe67f64d18cb46401fe6f5ea706175dd114c35d9190a259eb445059cd4d195951a0b458f7489f57d1f6e05741ccb956510f6d557475f55500388154f94b3754e35e65526be698521eee7c51e7b30d51e18ea051a1d633516b562c5159565950137b694edae85f4ec1a13e4ec162134db40bfd4d96db6f4cb874e849efdc9049d7b28a4987d4fa47eb42a2457a7ca8454e118b44fbf1ab44439e1643aae4364061a9a840552ebf3fe908213eed471b3ebffbeb3ebe16953d8370603d6536cd
  | 7, 2 => 0x9c1005419bd693879a0fd29197b38a88973f37aa97393fbb96a71b47967b9b2f96197ac695033d369340e5b99330670193133d3992fbfafd924cf0969093f3458df9b8d88d9bb81d8cc1c97f8c9ed8f18b82cc898ad2a9c58abff85e8a741f498a688b238a65daca894d077c892deb71891fffda87e8108187ce25af86963656858fe93484c38e0283a64b8382e436fb8218825681ac47a2817a339a812c6ba27ed387667cd086c37c979d667c9473127c78e71c79e044d479703135796e2e1978f638a1788e7f3978363ec0773ca50e771b1003770e867576247a4273da1a3673aa7b107370b1207299b43e71af608e70d8bcb1709ef2c16ef697eb6eed841e
  | 7, 3 => 0xdded0382ddb33992dcc891a5dcc36bb9dab96939daaa1e49d934b397d91336afd8c08098d89513fbd7eed8a7d69cfe7cd61f2136d525f279d329a4ced312bb01d1b30fc8cff66a26cfb39fb8ce7bb05fcd4aed19cbce5102cb91f9bcca50f29cc776f006c6ff8b21c50cdb72c42dccc2c32d5628c2147f52bfb1e31abe80a144bb948494ba86b80bba768e7eba54aadab94ec8b2b91d70d1b88a936cb5f8116ab59dcfffb48d1143b264335cb11e586cb0b3e14bafcc7e41af3cba3eaae28f8daa97b731a8f8f1dca8e88973a84d4061a606ceaea4fe4c43a4262dbfa2232d1ca215d866a16c86aba060ecf79f9c25189d8c511d9d1fb3389d1b52099d0e82e0
  | 7, 4 => 0xfed42039fe42d25dfdd5d6eafcb86c3dfc1593c9fc0261dafbce600afb589060fb2103c3f9eada21f99e83bdf97deb26f8ebe836f7dcab5ef7b1f84af79ab2b4f6edb79ef682a279f648d889f610c9ebf4647da5f3f0652ff342635bf2a773c4f22c7303f192bf46f0f205e9f0c74dc6f001b95bef9ab1c5edbd8510ec7dc5a4ebdd5badeaaaabf5ea12bcc9e9d46dc5e9577184e7d8ed96e725da1ee716cde7e6826355e5d0f2f7e590e7f5e531045ce47f18cce4450f88e422cd46e3a43ba2e338c113e2ff3498e285109de25084d9e24e8f19e1da6333e1ad5a6de0e803fbdf952a18
  | 8, 0 => 0xfee325e5fdf919b2f8ad5c21f8739231e1bfe3c0deee2561dcd4d7f1d3ddc970c5580fd0b16773e6ad0d49359c3a8c3987baa2dc850ef0a383d7014a7ec2570e79675eb66fad8d066c19aef86ad3d4086981f9dd64980b295fbc4a4a5b2202474c026c32
  | 9, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00f000f000f000f000f0aa00aa00aa00aa00aa00aa00aa00aacc00cc00cc00cc00cc00cc00cc00cc0000ff000000ff000000ff000000ffff00ff00f000f000ff00ff00f000f0ff000000ff000000ff000000ff0000aa00aa00aa00aa00a800a800a800a8330033003300330033003300330033
  | 0, 1 => 0xa800a800a800a800a800a800a800a8ff00ff00fa00f000fc00fc00f800f0ee00ee00ee00ee00ec00ec00ec00ec880088008800880088008800880088ff00ff00f800f800ff00ff00f800f8550055005500550057005700570057ff00ff00f000f000cc00cc00c000c0ff000000f0000000ff000000f00000
  | 0, 2 => 0xff00aa00f000a000ff00aa00f000a0ff00ff00ff00ff00f000f000f000f0ff00ff00ff00ff0000000000000000ff00ff00ff00ff00fc00fc00fc00fcff000000ff000000fc000000fc0000000000000f000f00000000000f000fff000000ff000000cc000000cc0000ee00ee00ee00ee00cc00cc00cc00cc
  | 0, 3 => 0xfa00fa00fa00fa00f000f000f000f000000000000000000f000f000f000ff000f000f000f000f000f000f000f0550055005500550055005500550055ff00ff0000000000ff00ff00000000e000e000e000e000e000e000e000e0aa00aa00aa00aa008800880088008800000000000000000a000a000a000a
  | 0, 4 => 0xaa00aa00a000a000aa00aa00a000a0ff00aa00ff00aa00ff00aa00ff00aaaa000000aa000000aa000000aa0000ff00ff00aa000000ff00ff00aa0000ff00ff00fa00f000f000f000f000f0ff00ff00ff00ff00ff00f000ff00f0ff000000ff000000f0000000f00000ff00ff00ff00ff00cc00cc00cc00cc
  | 0, 5 => 0x5500aa005500aa005500aa005500aaff00ff00ff00ff00f500f500f500f5fc00fc00fc00fc00fc00fc00fc00fcff00ff00aa000000cc00cc00880000ee000000ee000000ee000000ee0000ee00ee00ee00ee00ee00ee00ee00eeaa00aa00aa00aa00a000a000a000a0ff00ff00fa00fa00ff00ff00fa00fa
  | 0, 6 => 0xff00ff00fa00f000ff00ff00fa00f0000000000000000003000300030003ff00aa00ff00a000ff00aa00ff00a0ff008800ff008800ff008800ff0088ff00cc00ff00cc00ff00cc00ff00ccee00aa00ee00aa00cc000000cc0000f800f800f800f800f800f800f800f8ee00aa00ee00aa00ee00aa00ee00aa
  | 0, 7 => 0x990099009900990099009900990099fe00fe00fe00fe00fc00fc00fc00fcf300f300f300f300f000f000f000f0f000f000f000f000e000e000e000e0ff00ff00ff00f00000000000000000ff00ff00fc00fc00ff00ff00fc00fccc00cc00c000c000cc00cc00c000c0aa00aa00aa00aa0000000000000000
  | 0, 8 => 0xcc00cc00cc00cc00cf00cf00cf00cf55005500550055005f005f005f005f3300cc003300cc003300cc003300cccc000000cc000000cc000000cc0000330033003300330030003000300030ee00ee00ee00ee00e000e000e000e0ff00ff00ff00ff00f800f800f800f8fa00fa00fa00fa00f800f800f800f8
  | 0, 9 => 0x660066006600660066006600660066cc003300cc003300cc003300cc0033ff00aa00ff00aa00f000a000f000a005000500050005000f000f000f000fcc00cc00cc00cc00c000c000c000c0ff00ff00ff00ff00fc00f000fc00f0cc008800cc008800cc008800cc0088ff000000fa000000ff000000fa0000
  | 0, 10 => 0xff00ff00ff00ff00aa00aa00aa00aaff00ff0088008800ff00ff00880088cc00cc00c800c800cc00cc00c800c8ee00ee00e000e000ee00ee00e000e0ff00ff00ff00ff00fa00fa00fa00faff00ff00ff00f000ff00ff00ff00f0ff00ff00f000f000ff000000f00000aa005500aa005500aa005500aa0055
  | 0, 11 => 0xff00ff00ff00ff000000cc000000ccff00ff00ff00ff00000055000000550000000000000000aa00aa00aa00aa1100ff001100ff001100ff001100ffff00ff00aa008800ff00ff00aa00880f000f000f000f000f000f000f000f0000000000000000ff00ff00ff00ffff00ff00ff00ff00a800a800a800a8
  | 0, 12 => 0x33003300330033ff00ff00ff00ff00ff00cc00ff00cc0000ff000000ff000000cc000000ccff00a800ff00a800ff00a800ff00a8ff00ff00ff00ff0055005500550055ff000000ff00000055000000550000ff00ff00aa00000000000000000000ff00ff00ff00ff00cc000000cc0000
  | 0, 13 => 0xcc00c800cc00c800cc00c800cc00c8ee00cc00ee00cc00ee00cc00ee00ccbb00bb00bb00bb00000000000000008800ff008800ff008800ff008800ffff000000ff000000ff003300ff0033ff000000ff000000ff00aa00ff00aaff00ff00ff00ff0011001100110011ff00ff00ff00ff0088008800880088
  | 0, 14 => 0xff00aa00ff00aa0000000000000000f000f000f000f000f300f300f300f3ff00ff00c800c800ff00ff00c800c8aa00ff00aa00ff00aa00ff00aa00ff0000aa000000aa000000aa000000aaff00aa00ff00aa00cc008800cc0088ff00ff00ff00ff00ff000000ff0000330033003300330000000000000000
  | 0, 15 => 0xf000a000f000a000f000a000f000a03300220033002200330022003300225500ff005500ff005500ff005500ffff00ff0033000000ff00ff00330000ff00fc00ff00fc00ff00fc00ff00fccc00cc00cc00cc00cc008800cc0088ee00ee00ee00ee0000000000000000aa00ff00aa00ff0000000000000000
  | 1, 0 => 0xf000fc00f000fc00f000fc00f000fcfa00fa00fa00fa0000000000000000ff00ff00a800a800ff00ff00a800a8ff00ff00ff00ff00dd00dd00dd00ddff00ff00fa000000ff00ff00fa0000ff00ff0000000000ff00ff00aa00aabb00bb00bb00bb00bb00bb00bb00bb220022002200220022002200220022
  | 1, 1 => 0xdd00dd00dd00dd00dd00dd00dd00dd440044004400440044004400440044fa00fa00fa00fa00c800c800c800c8ff000000ff000000ee000000ee0000ff00ff00ff00ff00c800c800c800c8c800c800c800c800c800c800c800c80f000a000f000a000f000a000f000aff00ff0000000000ff00ff00330033
  | 1, 2 => 0xff00ff00ff00ff00440044004400440e000e000e000e000e000e000e000ef000f000f000f000fa00fa00fa00faff001100ff001100ff001100ff0011f000f500f000f500f000f500f000f5fe000000fe000000fe000000fe0000ff00ff00ff00ff00fc000000fc0000ff00ff00ff00ff0055000000550000
  | 1, 3 => 0xff00ff0000005500ff00ff00000055770000007700000077000000770000f800f000f800f000f800f000f800f0070007000700070007000700070007cc00cc00cc00cc00ee00ee00ee00eefa00fa00fa00fa00fa00fa00fa00faf500f500f500f500f500f500f500f5aa00aa00aa00aa0088000000880000
  | 1, 4 => 0xfa00fa00fa00fa770077007700770077007700770077ff000000ff000000ff000000f00000ff003300ff003300ff003300ff0033330000003300000033000000330000cc00ff00cc00ff00cc00ff00cc00ff0000cc000000cc000000cc000000ccf100f100f100f100f100f100f100f1
  | 1, 5 => 0x3300ff003300ffcc00cc00cc00cc00cc000000cc0000ff00ff00ff00ff00ee00ee00ee00ee0000770000007700000077000000770000000000000000ee00ee00ee00eef0003000f0003000f0003000f00030ff00ff00ff00ff0088000000880000000000000000000077007700770077
  | 1, 6 => 0xff00ff00ff00ff00cc00cc00c000c0110011001100110011001100110011aa00a000aa00a000aa00a000aa00a0330077003300770033007700330077ff00ff0000000000ff00ff000000ffaa008800aa008800aa008800aa00880000ee000000ee000000ee000000eecc00dd00cc00dd00cc00dd00cc00dd
  | 1, 7 => 0xff000000ff003300ff003300ff550055005500550077007700770077f300f300f300f30000000000000000ff00ff0011001100ff00ff00110011000055000000550000005500000055000000007700770000000000770077000000005500ff00000000005500ffee000000ee000000cc000000cc0000
  | 1, 8 => 0x30003000300030003000300030003ff00f000ff00f000ff00f000ff00f0000000000000000022002200220022110011001100110033003300330033ff00ff00ff00ff00cc00c000cc00c0ff00ff00ff00ff00cc008800cc0088ff00ff00aa00a000ff00ff00aa00a0000033000000330000003300000033
  | 1, 9 => 0xff00aa00ff00aaff003300ff00330000000000000000ff005500ff005500ff005500ff0055550000005500000055000000550000ff00ff0088000000ff00ff00880000fc00f000fc00f000fc00f000fc00f0ff00ff000000cc00ff00ff000000cc220022002200220000000000000000
  | 1, 10 => 0xff00ff00ff00ff0033003300330033f300f300f300f300f300f300f300f3ff00ff00ff00ff000000ff000000ffff00ff00ff00ff00ff00ff00f000f0ff00ff00ff00ff00050005000500053300ff003300ff003300ff003300fffa00f000fa00f000fa00f000fa00f0cc00cc00cc00cc0088008800880088
  | 1, 11 => 0xff000000ff000000aa000000aa0000fa000000fa000000fa000000fa0000ff00fa00ff00fa00ff00fa00ff00faff00ff00ff00ff00aa000000aa0000aa00aa00aa00aa00aa000000aa0000fc000000fc000000fc000000fc0000fe00fe00fe00fe00fe00fe00fe00fecc00c000cc00c000cc00c000cc00c0
  | 1, 12 => 0x880000008800000088000000880000f000ff00f000ff00f000ff00f000ff00000f0000000f0000000f0000000fff00ee00ff00ee00ff00ee00ff00ee050005000500050005000500050005ff00ff00ff00ff00ff00aa00ff00aa00000000000000000000ff000000ff000000000000000055005500550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x313050140205011240305110140302100f4020e0506403020d0c40b02050140302050a4020509014080705064030205014030501044030201004
  | 5, 0, 0 => 0x1b1d050104500030205014032221050650316051c04503021f051c5030220050151b021f050f5031405060450205061e1251b021d010050302161c0051b021a0519503020506185170216050650302050115503021406005
  | 5, 0, 1 => 0x3022e0506503021605015032d2b061550316051106516050604125021d052c065021f050612503162b050650302162a0c50302062900528021605275032616052551b021d05015021405090652402230506502160600125
  | 5, 0, 2 => 0x1b023105295081d05063b53a0216390650302050f385370216050650302050636503351605065030206001e51b021d050a51b341d100651d0509110651b331d320651b023130155030506290451b1d052f15503131605065
  | 5, 0, 3 => 0x3331644065030214051c51b312b06155030206004350316060004503021f060050302420506503022d1006503024105065030240050651b021d3f1551b021d0d0c503023e050650305061e04503023d060051b023c05195
  | 5, 0, 4 => 0x3024d0506503140511065030205064c50b0241050651b34312a1550302144b0650302050643503024a050651b021d100f5031f0506045241d490615503481605065030247050650302050646503022d050151b1d0645155
  | 5, 0, 5 => 0x520816050651b131d05015030205291c5025116050651b1d05110150302050601503022e051c50216051c1251b1d0550155030216490650314130506503021405015021605090651b021d4f155021405061251b1d4e06155
  | 5, 0, 6 => 0x30205065850302051c1e50334160506503020d05065020506291251b02310501503020557295241d30051550b02160506503022a0f155022d540615556021d10065030216550651b0231100650216540506503025305295
  | 5, 0, 7 => 0x30205290c5
  | 6, 0, 0 => 0x1b021d05065f61b131d050615603021605061261b02312a061561b1d0506045f61b021d05065e61b021d055d1c61b021d05011561b02141d060061b1d201106006021d0600121561b1d05065c1565b021d05061561b022006005a61b261d49251565924021d05066
  | 6, 0, 1 => 0x1b661d05110661b021d2a0519652030216050661b261d20052561b1d49062515628021d052715624021d050638603261d05251561b1d0506651561b021d05061861b021d05600661b641d05061561b023106001561b1d05066362624021d05066161b1d056006046
  | 6, 0, 2 => 0x1b6b1d0506676031d2b05061561b021d2a200c603021420050661b33021d100661b0231440615603021d2a0c1561b6a1d05065d656021d06001561b0249065a1561b021d05066961b021d05066761b0231050668624021d051c1561b02161d1c0061b1d050667046
  | 6, 0, 3 => 0x3021d20051c61b141d05060461d050604121561b021d204b0661b2005065a04600030214050651b711d051106624261d05251561b1d0600047061b021d6f061561b1d6e44061561b021d10060061b021d06006d61b1d2b200506656021d05066861b1d05066c156
  | 6, 0, 4 => 0x1b021d20050161b1d0506047861b0205065d5a61b310506041561b021d06007761b1d051c6215624261d05061561b1d2b060c1561b02761d050661b021d05191c675021d05061561b1d05747315602160506121561b021d0572066591b341d05066031d051106156
  | 6, 0, 5 => 0x1b021d631c0061b221d2105066561d0506041561b021d6e200661b1d2005066561b341d0506386030205062915603021d05600661b7b1d44061561b161d051c0461b021d7a061561b131d20050661b0231050615600030216051c51b021f1d051c61b021d0600796
  | 6, 0, 6 => 0x591b021d1c0061b26161d052561b1d05060470682021d05065d61b021d81801561b1d100506046591b027f050661b021d067e15603020816050661b261d057d1567c021d060015603021d05066761b711d21050661b341d051c156240205065a156001b021d05015
  | 6, 0, 7 => 0x21d2005061261b021d05571961b02161d2a0c61b020506195a61b1d0506047961b027f0506386031d200511066030214160506603351d050615603260216050661b021d84050661b1d05060477603021d060070683021d05061561b021d06290061b021d0668006
  | 6, 0, 8 => 0x21605061251b028705061561b1d05631c0461b023120050661b0241310506603023105061561b8705060415603021605062561b341d2a0c1561b021a05067961b021d051c8661b161d2b050661b021d1c003861b027f051c1561b1d05110619685021d0506156
  | 6, 0, 9 => 0x1b2d1d2b0615656021d20050661b267f05251563a021d39061561b3405065a1567c021d05061561b1d8c05061561b1d3005251561b161d05110661b021d058b0665903022d050661b022d8a0615637021d05061561b021d05631c61b0205068915688021d0506676
  | 6, 0, 10 => 0x591b0206005a603022d050638603021d10050661b02911d050661b1d0506290461b1d0506680461b021d051c9061b021d490677600030205062951b021a06001561b021d8f8e156591b1d051c0461b13161d050661b022e1d050661b02161d050161b021d058d066
  | 6, 0, 11 => 0x1b021d06001e61b021c005a1561b021d05069761b0206005a3861b02050696156591b261d052561b02951d050661b021d10060c603021621050661b941d05061561b1d051c043861b0293050615603022d051c156030205061e1561b921d05061561b021d0506686
  | 6, 0, 12 => 0x30299051c1561b023116050661b021d2006006591b05065a04603021606001561b1d200600046031d0600041561b1d8c2005066591b1d2b050661b1a0506041561b261d05253861b021d0506986591b021d2a0c6030216054b0661b020506635a603021d05631c6
  | 6, 0, 13 => 0x1b1d2b05063861b02a005061569f021d05061561b1d05069e1561b021d065d0061b029d05061561b0205069c156030216050629603021d05066861b343105061561b021d2a0c3861b6b1d05061561b021d9b050665903021d051c61b021d05063661b029a050f156
  | 6, 0, 14 => 0x3021d051c38603a51d050615656341d05061561b021d05320661b05065a043860b023105061561ba41d06a31561b1d2b051c1560302160539066022d0506121561b331d20440665602161d050661b021d050f38603331d440615628030216050661b1da206a1156
  | 6, 0, 15 => 0x1b1d05631c626031605060415603022d39061561b023e1d050661b02a71d050661b1d05111c1561b1d05061e04603481d05061561b021d2aa61561b023d1d060061b021d49061561b331d490615600030205061e524021d06001561b051c5a041561b1d490604156
  | 6, 1, 0 => 0x1b021d051c6763a030216050661b021dab050661b021d06190061b02aa06001561b1d05065d0461b1d2a2b0c15603021d20060061b021d0506a961b021a20050661b2605255a1561b022d1d100661b021d05601c61b021d0506a861b02411d050661b02401d05066
  | 6, 1, 1 => 0x21d050906156591b0231050661b2b05065a156241d0506041560302142d050661b021d0506af61b161d060004600030216060051b022a0c5a1561b021f1d060061b021d42050661b021d20ae0661b021dad051961b6b1d200506659021d05061261b1d0506ac156
  | 6, 1, 2 => 0x1b02141d051c61b1d2005111c65956021d05066021d051c1215603021605061e61b021db0061561b0511065a1561b027f05067761b0220051c5a61b021d2049066021d05061238603021d49061561b021d1c007061b341d06001561b021d0600436030205060f156
  | 6, 1, 3 => 0x302162005066241d0544061561b021d05064661b022d1d05016031d2005060461b341d440615602511d05061561b0231051c1561b1d4406b215603710216050661b023105063861b1d0506b115688021d050615603220216050661b341d05066861b33161d44066
  | 6, 1, 4 => 0x56021d051c1561b021d06b415600031605060451b1f1d0506046021d54050615652081d05061561b1d0506621560003021f0506556021d05063861b261d05b21561b1d0560110661b021d0506196b3021d05061561b021d47050661b020560065a61b1d050619046
  | 6, 1, 5 => 0x302162a050661b021d10051c603021d5506156021d0506b91561b024a1d0506603330216050661b1d1005b806603021605060461b021d060086603021d05b70661b1d0511066761b027f06001561b021d0cb61561b261d05b51561b020506675a603021d05065d6
  | 6, 1, 6 => 0x591b1d06000461b200511065a61b021d051c7761b021d84051c61b02141d4b0661b02312a0c1561b0206005a706030216050600624021d2005066021d2005090661b021d051c7061b341d05061561b021d05064361b1d0525bb1561b021d0663006021d0506ba156
  | 6, 1, 7 => 0x1b1d0506bf1561b14131d050661b021d0506be603022d06001561b02141d0501656021d2a0c156030216054406603022d2a0615688021d20050661b021d051c7961b021d0600bd61b021d4d050661b141d05110661b021d05064c6bc021d05061560b021d0506156
  | 6, 1, 8 => 0x1b021d05c30661b1d1c0004156560205065a1561b021d05c206603025316050661b341d49061561b261d05257761b1d0506048661b1d060004386591b331d440661b7f05060415603021d050619603021605061c6c1021d05061561b02161d490661b1d4406c0156
  | 6, 1, 9 => 0x1b021d0506c561b02531d052961b341d20050661b0205065a70603341d05061561b021d2a0c7961b331d44063861b021d05291c61b021d05681c61b021005065a61b021d0506c461b1d05066304603022d44061561b021d050601603021605062761b022e1d051c6
  | 6, 1, 10 => 0x1b021d0600c862402161d050661b021d051c9761b021dc249066032d0506041561b0205065a7961b027f49061565903021d06006591b021a0506603020506c71561b021d05069061b0205065a7761bc61d49061561b261d25001561b1d2b05067961b331d441c156
  | 6, 1, 11 => 0x1b06005a0415603021d06003861b021d2a680c61b021a05063861bcd1d05cc156cb021d0506156c9021d050615603021605570661b1d2b060015617021d05061560302ca05061561b0205631c5a61b1d200506bf6c91d0506041561b021d2a0f1561b021d300c156
  | 6, 1, 12 => 0x1b3344065a1561b021d2006d061b021d055729656023105061561b020506685a603021d0506636591b02051c5a6591b021d490661bcf021d050661bc6021f050661b1d1106001561b021d201c00603021d1c001561b021a051c1561b021d0600ce61b027f2005066
  | 6, 1, 13 => 0x3022d20050661b34161d0506603021405061561b021d06006761b021d491c1561b1d2a0c0415603021605060c61b023c20050661b02051c5a3861b021d49063861b331d06d21561b021d0d050661b02d1160506603029905061561b021d600600659031d0506046
  | 6, 1, 14 => 0x1b021d05290c6030216051c1561b1d20051c0461b022d1f05066031d051c041561b021d05065861b2b1a0506156031d0506043861b021d0506d361b1d2b05061561b331d60440661b021d051c1e61b022a1a0c156
  | 7, 0, 0 => 0x1b021d0600801571b1d054406251571b26021d49061571b021dad2005067001b021d05600660302081d05061571b021d2005066771b020506005a1571b021d8f051c1571b021d0511061571b022a05065a1571b330205065a1571b02161d051c1571b0205065a04157001b1d051106156001b021d20051c6
  | 7, 0, 1 => 0x1b021d060070603021d0506251571b021d2a050c1571b02141d20050671b021d2105061571b021d05571c1571b029a1d20050671b0205061c5a1571b26021d20050671b021d8106001571b021d0506d21570326021d05061571b021d058a061571b020544065a157001b021d05066761bcd021d051c157
  | 7, 0, 2 => 0x1b021d0506801571b1d0506d504157001b02161d051c6001b023105061561b021d2005110671b021d054b061571b021d05631c157001b02141d050661b021d0506b6157001b1d200511066591b021d05060c700021d050612156d403021d0506157001b022005065a61b021d0560440671b021d200506257
  | 7, 0, 3 => 0x1b021d0506a61571b020557065a157001b021d1005066591bc6021d050671b021d0581061571b021d6e05061571b02d61d06001570056021d05061561b021d050c1c1571b021d0506291571b021d0506681571b021d05067315724021d0506251571b021d0506d51571b021d05060c3871b1d05060473157
  | 7, 0, 4 => 0x1b1d0600041561b0205060c5a1571b02d61d05061571b02311d0506157001b021d05631c61b021d2006001571b02161d05062571b021d2a05067971b71021d06001571bc6021d051c1571b0214161d050671b021d05067d1571b021d0506007071b2602161d050671bc6021d05063871b7b021d0506157
  | 7, 0, 5 => 0x1b331d44061561b021d06d7001571bc6261d05061571ba4021d06001571b021d300506157001b021d0506296001b021d05066861b021d2a06001571b33021d060015700591b021d051c61b021d06000415703021d0539061571b66021d05061571b022d9a05061572803021d0506157591b022d1d05067
  | 7, 0, 6 => 0x3a03021d05061571b021d051c8e1571b021d061c001571b021d4406001571b02161d21050671b1d20050604157001b021d051c3861b33021d44061571b22021d05061571b711d0506041571b022d1d051c1571b021d05061e1571b029a1d05068671b26027f05061571b022d1d05063871b021d0506cc157
  | 7, 0, 7 => 0x1b1d050600041571b022a1a05061571b021d0506d71571b02161d06001571ba4021d05061571b66021d200506700591b0205065a61b021d05d806157591b021d0506257001b021d20060061b1d2a0506041570003021d06001561b331d0506041571b02161d054b067591b029a1d05067591b26021d05067
  | 7, 0, 8 => 0x1b021d05251c1571b331d0544061570371021d05061571b1d0544060415756021d05060c157001b0205065a3861b021d0506253871b021d0506a11571b029a1d051c1571b26021d051c1571b02161d05062971b1d050604a11571b029a1d05063871b26021d05063871b023105060c1571b02991d051c157
  | 7, 0, 9 => 0x1b161d0506041571b02da1d0506157000302160506156001b1d2005060461b02d91d050615700031d0506041561b021d5706001571b02531d05061571b021d05061915703021d2005061571b1d05061c04157001b021d05061e61b021d0600a3157001b02051c5a156001b021d49061561b71021d2005067
  | 7, 0, 10 => 0x1b021d2005060071bdd021d050615703021d0506001571b021da205061571b021d0506dc1571b021d8f05061571b261d0506251571b1da2050604157001b021d05065d61b021d2a20050671b021d0506db15703021d2a05061571b33021d20050670333021d05061571b021d20050604703021d050604157
  | 7, 0, 11 => 0x1b021d0506680c703021d05061c1571b1d055706041571b021d2005440671b021d05060f1571b021d0506a31571b021d060c0015703021d0544061571b020506255a1571b02142d1d050671bcd021d05061570024021d05061561b021d2a060c1571b021d05ae06157001b02161d060061b260205065a157
  | 7, 0, 12 => 0x1bc6021d0600157000003021605065001b021f1d050661b02de1d05061571b02161d20050671b021d050663157001b021d05061960003021d200506603021d0506271571b7102161d050671b021d44060c1571b2202161d050671b02161d05061e71b021d2005061971b021d0549061571b021d2005061c7
  | 7, 0, 13 => 0x1b021d0506e01571b021d2005570671b021d0506bb1571b021d0506df15703021d05570615700591b021d060061b021d0506b51571b02161d05060071b34021d05061571b021d0506b21571b02161d2a050671b3302161d05067001b341d05061561b02161d05060471b1d05060c04157001b161d0506046
  | 7, 0, 14 => 0x591b1d05060461b021d051ccc1571b021d2005060c703021d05060c1571b26021d05067771b022d1d44061571b02d11d0506157001b021d05066361b0253161d05067001b021d1c001561b02161d05061c7001b021d06003861bc61d0506041571b022d1d06001571b02161d05440671b022d1d2a06157
  | 7, 0, 15 => 0x1b029a1d06001571b26021d0600157591b021d0506007001b1d0506043861b021d20051c1571b2d1d050604157591b021d2a050671b021d0506c71570003022d05061561be2021d0506157591b33021d05067591b021d05060471b71021d051c1571b021d0506c01571b021d0506e11571bc61d054406157
  | 7, 1, 0 => 0x1b33021d051c1571be4021d05061571b021d0560061571b021d051c041571b021d2a0506387001b0206005a1561bc6021d20050671b021d0625001571b33021d05063871b02161d05570671b021d0506631c71b021d0506e31571b02ca1d05061571b021d05060438703021d050612157001b1d051c04156
  | 7, 1, 1 => 0x1b021d054406387005903021d050661b021d0506e71571be61d0506041571b021d0506d0157001b261d05251561b021dad0506157591b021d05061c71b021d051c001571b021d0506671571b021d05068e1571b021d0506e51571b021d0506003875203021d05061571b021d2a051c157591b021d0544067
  | 7, 1, 2 => 0x1b1d057406041571b02141d05061571b1d20051106157001b1d2b05061561b022005065a1571b02161d05060c71b33261d05061571b021d05061c3871b9a1d0506041571b261d050604157001b021d2a0c1561b021d05441c1571b02991d05061571b710205065a1571b26021d05251571b02e61d0506157
  | 7, 1, 3 => 0x3021d051c1561b1d2a2b05061571b021d2b0506157001b05065a041561b021d0574061570003021d05063861b1d050625041571b341d05060c1571b022d1d2005067
  | 8, 0, 0 => 0x1b021d05060c157001b02161d050661b021d0557061571b02161d0506157001b021d20050660003021d05061561b021d05061c1571b021d0544061571b021d0506001571b021d2a05061571b33021d05061571b021d050604157001b1d0506041561b021d2005061571b71021d0506157001b021d0600156
  | 8, 0, 1 => 0x1b0205065a1561b021d0506251571b029a1d05061571b26021d0506157001b021d051c156001b021d05063861b022d1d050615700591b021d050661bc6021d0506157
  | 9, 0, 0 => 0x1b021d0506156
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 60
  | 9 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffeef39b5ba56d37f79bd3dfadaed18f66e7506c07b01bc01ffffceaffffcbaf93f84fe43fe056d37f79bd3df52512e709918a
  | 0, 1 => 0x46927359ad2dfffffeeffffffafffffffffffff0482510924255fffefbffffeffa92c808642c20fffceaaf76c30f93c80fe43ca0
  | 0, 2 => 0xfffceaffffcbafffffff39b5baffffff2010100ffffffffffffff93f84fe43fe00003150000345f93f84ae42f60ffffffaf76f75
  | 0, 3 => 0xdef7fff39b5ba0000000c64a45ce34e2d38b4baa92c808642c20ffc808fffc800ce34e2d38b4ba56d37f29343550000000824245
  | 0, 4 => 0x56d06a79bd09afffffffffffff50130478013c0ffdb0cfffdbc0ffffeef39b5baffffffffdbffaf93f84f2035a0ffffffaf76f75
  | 0, 5 => 0xafecfb87fec3ffffffff7dbdbaefbef3dfefeffffdb0caf74b40f93f84fe43fe0fffffffffffff56d37f719919afffffffffffff
  | 0, 6 => 0xffffeeffffffa0000000000000ffffeeffffffafdbfd5ff67ff5fdbfd5ff67ff5ffffffae52f60ceb6f3dbaf6fffffffffffffff
  | 0, 7 => 0x482510924255fffffffffffffde75eef39b5bace34e2d38b4baffffee2010100fffefbffffeffadacc08f66c3056d37f2010100
  | 0, 8 => 0xadaed18f66e75a92c808e66e655491557125195a92e808e42e6052512e709918afffffff39b5bafffffffbbf7ffdef7fffbbf7ff
  | 0, 9 => 0xfb7daef6dbdaaab6eaa8edae6afffffff39b5ba2108000c64a45adaed18302430ffffffffdbffaadaed18f66e75f93f84fe43fe0
  | 0, 10 => 0xffffff79bd3dfffca59fffca55adaed18f66e75fffceaffffcbafffffffbbf7ffffffeeffffffafffceafe53ca050130478013c0
  | 0, 11 => 0xffffff2134115ffffff201010000000059ad2df06c07b01bc01fffdb5dfffdbd531cb1d2c74b45000000dfefeffffffff79bd3df
  | 0, 12 => 0x508908affffffff77ff506c07b0134015ffbff7ffeffffffffffa652d20f93f84a642d20ffdb0c2010100ffffffae52f60
  | 0, 13 => 0xadaed18f66e75fdbfd5ff67ff556d37f201010006c27b09bc25ff93f84fecbfeaf93f84ffeffffffffff2010100ffffff2934355
  | 0, 14 => 0xffffff2010100ce34e2d38b4baffeed9fffee7556d37f79bd3df06c07b01bc01fffffffaf76f75fffffffe53fe052512e2010100
  | 0, 15 => 0xce34e2d38b4ba52512e709918aafecfb87fec3fffd90cfffd980ffbff7ffeffffadaed18f66e75ffffff201010056d37f2010100
  | 1, 0 => 0xceb4f3d3af4bfdef7ff2010100ffda7bfffdadfffffffaf76f75ffff8cfffffe0ffc808fffdadf56d37f79bd3df52512e709918a
  | 1, 1 => 0xadaed18f66e75a92c808642c20def7ffab36775f93f84fe43fe0ffffffab367758ca6d18b2667531cb1d2c74b45ffc808fffd88a
  | 1, 2 => 0xffffffa652d2031cb1d2c74b45ce34e2dbaf6fff93f84fe43fe0ce34e2d38b4baf93f84fe43fe0fffffffe53fe0ffffffa652d20
  | 1, 3 => 0xffc808fffc800f93d84f643da0ce36e2db8b6fa31490c2450900adaed1dfefeffdef7fffbbf7ffef3ce2d7cbcba56d37f2810340
  | 1, 4 => 0xdbaf6fffb7daef6dbdaaf93f84fe43da0fb7faefedbfea5011047001180afeefb8ffee7f0480510124015ce34e2d38b4ba
  | 1, 5 => 0x51ad09fadaed18e42e60fffffffffffff02402a009800a000000dfefeffca34a2d28b4aaffffff2810340000000d6cbcaa
  | 1, 6 => 0xffffffaf76d30000000000000056136679893da52512e709918affc808fffc81f54935579253d506c07b01bc01fadaed18f66e75
  | 1, 7 => 0x6c07b51bd09fa92c80d6cbcaade75ee2010100ffc808fffc80000000000000000035a600035aa0024f3000243ff93f84ae42f60
  | 1, 8 => 0x10410c2010100ff3fe6ffcbffa000000508908a000000508908affffffaf52f70ffffffaf76f75ffdb6efffdbda02402a009800a
  | 1, 9 => 0xdfefefffb7fae2010100f93f84fe43fe0a92c808642c20ffca08fffca40ef3ee2dfcbefaffc859fffc81552512e2010100
  | 1, 10 => 0xffffff709918ade75eef39b5baffffff21bc11fffffffffffdbaffffff245090056d17f71bd19fde37e6fb8b7faadaed10924255
  | 1, 11 => 0xf93f8478013c0d83784fa037e0fffffffffffffffffff78113c056d37f78113c0e93e80de43ee0fffffffffffffad2ec08f42e70
  | 1, 12 => 0x2000800240cef4fbd3bf4bf00c0190034005fffffffffffff2108000440800fffffffffffff00000001ac01f0000008642c20
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffe0c38303800000f381c1c30d8ed00360e340fc0ff03fc03ffff0e0ffff038f03f00fc03fc000000f0000000f2712ffc9f1cb
  | 0, 1 => 0xfff0e0c3e30380d8edf0360e340000000000000fff0e0ffff038fffff0ffffffffff0e00360030f03000fc03000
  | 0, 2 => 0xf03000fc1f000ffffffc383038ffffff0000000ffffffc3e3e3cf03f00c003e00000f1f0000fc7f03f000000e000d8edf0360e34
  | 0, 3 => 0xce30efc3830380000003c7cfc7ce30e0c383038fffff0c7e3e3cffc000fffc0000c00c0030003000000f0000000000000381c1c3
  | 0, 4 => 0x381c000f03f0ffc1ffc300000038001c0ffc000fffc1c0fff0e0c383038ffffffff83ff8f03f00c003000ffffff0360e34
  | 0, 5 => 0xf03f0fc41fe03ffffffc7e3e3ccfbef0c3e3e3cffc0000360000000e003800fc00d8edf3b7cff700000f0000000fff0efffff1fb
  | 0, 6 => 0xfff0e0ffff1f80000003c1c1c3f03f00fc1ffc0f03f00fc03fc0fdbfd0ff63ff4000e0f0000e00ce30e0c383038000e0f381cfc3
  | 0, 7 => 0xf27120c483008cfbeffc3e3e3cfe71efc383038ce30e00300030ffffe00000000fffef0ffffe3c0d80c0036003000000f0000000
  | 0, 8 => 0xd8ed03f7cff7fffff0ffffffffdb1d0ff631f4000e000000e00f2712fc0830080d8edf0300030ffffffc383038ce30efc383038
  | 0, 9 => 0xd8edf3b7cff7024e2f009ce0bf03f0fc00300031cf103c7cfc70d8ed00300030ffffffc383e38000e000000e00f03000fc031c0
  | 0, 10 => 0xffffff381c1c3ffc000fffc0000d80c003600300d80c03b7c030fffffffb9f1fbffffe0ffffff8fff0e0fc030000fc0f03be01fc
  | 0, 11 => 0xffffff0360034ffffff03e003c000000381c1c3fff1ffc7ff03fffc000fffc1c031cf1f3c7cfc7000000fffffffffffff0000000
  | 0, 12 => 0xfc9f1cbffffffff63ff40fc0ff0360034f03f00fc03fc0ffffffc7e3e3cf03f00c403e00ffc0000000000ffffff0000e00
  | 0, 13 => 0xc0ec00300e300d8ed03b60ff4f2712f00000000fc0ff03fc03ff03f00fc9ffcbf03f00fc1ffc3ffffffc483008ffffff0000000
  | 0, 14 => 0xf03f0f0000000ce30e0ff9f1fbffc0c0fffc0300fc0ff3bfc1ff00000f001c003f03f0f0000e00fffffffc03fc0f2712f0000000
  | 0, 15 => 0xc03000c003000f0310ffc1f1c3ffffffc7ffe3ffff100ffff1c0ffbff0ffe3ffc0d8ed00000e000d8edf00000000fc0ff0000000
  | 1, 0 => 0xcfb0f0c3e303cce30ef0000000ffc000fffc000ffffffc7e3e3cfff000ffff1c0ffc000fffc1c3f2712ffc9f1cb00000f381c1c3
  | 1, 1 => 0xfffff0c7e3e3c0d8ed00360e34ce30ef0300030f03f003800fc0ffffff03000300c00c00300030300f0f3c1cfc3ffc000ffff1cb
  | 1, 2 => 0xffffff0360e34018e1f387cfc7ce30e0fb9f1fbf27f20fc83fc8cff0f0c3e303cc03e00f803fc0ffffffc003e00ffffffc403e00
  | 1, 3 => 0xffc0f0fffc03cf03f00fc03fc0ce30e0c38303831cf1f3c7cfc70d8ed03b7cff7ce30effb9f1fbfffff0c7e3e3c00000f0000000
  | 1, 4 => 0xfb9f1fbffffffffffffff03f00fc03000f27f2ffc9ffcbf03100fc031c00fceff03fce3f0d80d00360034fe71e0c783038
  | 1, 5 => 0xffff1ff0d8ed00000e00ffffff3b7cff70fc0ff03fc03f0000003b7cff7c23020c083008ffffff0000000000000fffffff
  | 1, 6 => 0xffffff0360030f27120c48300800000038001c0fff1ffffff1ffffc000fffc03f00000038001c00d80df037c0370fcef003e0e3c
  | 1, 7 => 0xfc0ffffff1fffffff0ffffffffe71ef0000000fff120ffff0080fc0f003e003c003fff0003fff003fff0003e3f000e000000e00
  | 1, 8 => 0x30410f3c1c1c3fe3fe0ff83ff8000000381c1c3f27120fc9f1cbffffff0300e30ffffff0000e00ffc000fffc1c002402f009c00b
  | 1, 9 => 0xfc1ffc3f27f2f0000000fffff0ffe3ffcf03f00c403e00ffc000fffc000ce3ee0c383e38ffc0d0fffc03400000f0000000
  | 1, 10 => 0xfffffffc9f1cbfe71efff9f1fbffffff03fc03fffffffffff038ffffff0460e04fff1ffffff1ffce30e0fb831f80d8ed00000000
  | 1, 11 => 0xf03f0038001c0c03000f8031c0fe3fefff9fffbffffff38001c000000f38001c0c03e00c003e00cfbefffbfffff0c0ec00300e30
  | 1, 12 => 0xcff0ffc3ff03f01c01f007c007fdbfdfff7fff731cf100460e04fffffffc1ffc300000003fc03f000000c7e3e3c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 232 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 232 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 232 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 232 then wireAt i else 0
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
  | 4 => 4
  | 5 => 42
  | 6 => 327
  | 7 => 346
  | 8 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x9222dd049131c6cd8c77d456116ebd7d
  | 5, 0 => 0xfbd4c18cf4fc2fb1ebafb8f3d25d3e8ed16c2857cd638d21cbd1fba6c2b15f91b1f1dd41b17168d5aeb668c5a8f8f1dca5afea9b9be3116393db04bb9250df118c2e8c378ac5be3b868cbeae8591f2668038a3137fc73a0a7e64a25d7d738c267af4f48978b999af764a648a64d296f45c87b1ad5793db3a4d8d7eda47af54cf47a53af644b86bae42c2f8a7362fdb6733b949d62ad527cd275f04e81adcd2bd13ae118509f90ebe
  | 6, 0 => 0x2d06717c2ba2c5162b87abd72b0698172a6d51aa29f59a8129bf60d5256ef995245530922441bf7c232c2808204f73f51f2c41c41ef12a161ed0917f1e87dbcb1dd5703b1d6f04e01d1800ec1cc42b921bbf30811b14db171a9195361a17f44919cca8b6192d5aee18938d481882c84315b109e4150b744d14ea08fe14dddf3f14b4d4261356cb8611d9e1f51148f57b1129c1de0f83da8f0f3541e20f14369e0ef2d5c80d153b6b0c577cb60c3918530b853b630b7335030b23985b0ade61b80aa0adf30a9a57250a96f6710a0e2cf909c4a15307e5ec8d076ee042054cddb10528d9f80477cc9303db5b7e0374dd6a013709bf00c0af2c008465ad00509b8d
  | 6, 1 => 0x641e4f0663a3d611622aba9a60e05c6a5f857c045ecc6f865ca320dc5b6836885b0ca6295a6363595a3481b859eb445059464d285944bcf258ae5c3258937a20587bd1ea5791a4fa547c487753e8730f52e9702f51a1d63351315cf4502c28744f71f73d4e62032e4ddff5794c8149094c238cb64c026c324b21b40d4b0e371a4b0157994a29869c46fb0ce14689fa35451ea49d4302f0a142be356f428fedc8428ec1914108ea8740ca2c113ffddb293cc07a573c217acd3c05668f3a438e3038e512ec37944ba335d533b635335cc73414a9a333b2c2e933a1aa8f338dedbf332ed31a32ecb2f13223d9cc31c2f9e53070309a2fc8f3cb2f658c832f521b6d
  | 6, 2 => 0x9422c2ee9283b1f2920916d09164150d9042e3908eed6b3f8e5913108d727e8e8b9fdf6e8b9171568b6396a88a688b23896acb29891266fd889b0d9a8764d00586ec79ea852d4680850ef0a383db916383d7014a8398d695834029a382c550b5815fc6a3802739857fcc528e7e41586f7cf134437ac059917a0db6207975fb6178afc63d7887a36a774288537538bfd374f4da5774dcdf97749def687470c9f47463797773a90bd57361db9472ca20af72a9630572078a6271d3b7bf711808a56f5520226ef0aa616eb612ac6d9f6a4c6d4f6a996c16f9346b03379e6a9bc5cf69606e0366c2c4d166759470653c547f6503583464d2602f64c8f76464980b29
  | 6, 3 => 0xc14390b0c032273fc02ac938bef9a236bd29ff91bbd1d526ba7ffc53ba0f3d72b9a5527ab7118b2ab69ed414b6408cfcb62e02dbb60ceb83b50f724bb4fc0135b4d04d5ab365199bb2811632b2345686b20b5f20b209528db1d89cc6b13d9553afde98e5af917ab4af612d0faeead27caeafe1d8ae638e6bad0d4935ab7c5535ab4ddc98ab32532ea9db4fa0a9c441f4a8e88973a75f8f87a6e7396ca664033fa5d1946ea5be4fbfa5b0fbd7a561d4aea40fbc0fa3607b5da1f5456fa14c5297a0db5eeb9d6af6369c79d3549ba7dfdf9b373f0b99ece0db99a8af8b9760e4a89748f9ee96f4814d96bd71d69645cd7a95e2360395362b009477b5f49465ca78
  | 6, 4 => 0xf89b9b82f7e83228f7acec51f79922f9f69dd3f8f51673c9f4d46d83f3cc1599f2e2d35cf2de94dcf2dd960cf24345fef12f025cf0c15022eff1f946ea0617d8e9c23747e9122a6be8bbb9a8e1bfe3c0e18510c5e0d7e50ee0cbaea8e069a1cedf7087b0df66446adeee2561dd3b8ac2dbc3c8bdd882408bd84bc084d7f17e4cd5bb52b7d58657c5d572e6afd4c6bd86d3ddc970d3cbc9aad38973eed3044fddd19c2494d11cc44cd0b81ce2d024951ecf1d8f06cd8eb6ffccb235e0cc2e7be3cbfdedf2cabed123ca5ebb05ca50f29cc9d3344ac94b654dc7f6cc06c5fcc5ecc5cc53f0c5abbb59c4a5ebcbc44aeb5ec40a7b91c3ae0080c335979dc1850b08
  | 6, 5 => 0xffefd6defee325e5fdeef0cdfdb2703cfd4b70cffbd1ac13fa1aafbc
  | 7, 0 => 0x2a5b8bb72a4069c229c520272988420628fba00527019c242695ba4b2536d5d123c3fbec231f5c55231af691224067bb20f6098b20d882eb200bb9b71fdb03f01f7219181e23f1621de1000f1ce02ad81bf7625e1ba83b7f1ba2468b190153b618b39ffb187ba7b11845e2d518117ee517d5641c1647796015c1989a15bd263b1527dec91465ecc913c64c3813c3225a135bf4211349993b122985dc10828d5d0ef2b9110e9b0d340e6bfd2d0df5a29a0d9deeab0c4fb6220c4eaa370bef5afb0ba294340b853ec70b23e43b09e4a63d095590d8069774240633bde905a2c166054b611801e1997601c6c79500e57b52008ed83c005894860047c90e0013884a
  | 7, 1 => 0x652e58d164f4aa6963b5424963039f2962d827336129d14d5f1461785e77bab25d7870e45c3860665ba5fc535abe33c85a9ec3e858a4851457d2d3e555a81a3d558b1d7654c4f42e543c9f41538c39cc5259e4495210d32251bbe01c5095a062503c32464e4e465e4c387a284a42883c48943256480baa064778819e46f9792b46d28cc846ab842b46a318ea452daa4944de836a3ef7e0853e57e5893e53fa0f3e1a57833d1ff6303b9a1fb93b0fcc943a3271b73885bb833847de3e3778782835d533b634989df7343a07d433edb38d33d6a4d63318f0213302187b32a06b56304731c22fa4386f2e09f1da2d0c838f2cc69b9c2bea1a7d2b18e4bf2aa7e5e5
  | 7, 2 => 0x90cdbd358f9d38368f515e738eaa7cb38e085d598df636c48d26be568c7fa0148b5addb28b4bf21089778eb98968f9af89419dd988413b2f870c7ed486078d5185c3903d84d9840a84b95f0e843ac07583bda2bb8397e527834f0cad8241fd6082171d5481a0b6c7816f442381572bcf806400387fe9432a7f8dc6797f53fc897ec2570e7e15d51a7d8a49607ceb13397ba0b50979911df5792a648478382b0c7763797b7521f3e374f5390574f4da5772ae5f9b713a240b710f362670f26a497076e6096fad8d066f76da306d1d52026b2803c46a4a91dd6981f9dd68c18cd868a04e1868190a0766c2c4d16679b06066563e1b66137aa165ce8fb965a692ae
  | 7, 3 => 0xc2d49882c2d466bac1245bdebfcda5e8beae3d26bad8bdc6b9ec6029b9af6217b770c560b73a2bf3b726baddb5f1178ab5839954b2f3432db209528db144af7dafe2f2f3afdc632cae8b2317ace216eeacac4225ac74a098ac60696fab4d653fa99f0f59a9981de2a96de1b4a8a1f013a74186d9a6c1234ba69ad0dea4cedf55a4348835a42fc0f9a42974bba3058ae0a2fc98dca26f9808a1ce1149a19abde6a157b65ca01865279fe837d69f28facc9f13d1c49edb26699e012eda9d85a9549d5b78939d145ff69c681b3f9c21a01e9b08d8a698371a4796b4601a96475a6b93e71bfc93caca7891bc625491b10985917c1da590eafaf190d842bd90cdca03
  | 7, 4 => 0xf1b43e60f14f0746f09cea16f0626435f01f12d2f01b69a1ee61fca2ee094dc8ed7b321eecd007a7eb7e2df2eb787581e69cb4a2e52ac1eae4ec3c67e3d3a667e371475ae30f5844e26c4c49e2026c9fe14fe21bdfffffcadf66446ade51a9e4dd2e416bdb7feb85dad1dbb1da118067d943080fd86344dfd862bfc5d84f4eafd7e7aadad6afbb81d667fd04d52f0985d44c9dbcd40e7f37d34d62d7d33b58dbd2e2d68ad230e969d21de57ad1cbb570d13f6effd06f8f94ce8958bbce785c3dccd74ee9cccef40dcc4da295cc32e0c7cbfdedf2cb9f5f90ca2185aeca119da5c9e4c72ec9cc69dbc8ba4324c83d06e6c7cd948ec5ff876cc466781dc3c3a895
  | 7, 5 => 0xffe6036cfe7f0466fe665596fe13bcf3fc69455efc456964fbc143aafbad4607fb74ec09fb2d8363fab221f7f9e9146af9d1b0d3f993e6e5f8da2a59f7e06398f7a23b00f6f1a1a7f68df75ef5dc4082f5c234bef4d5a77bf3ba172bf3036102f2fa1950f1e31fc0
  | 8, 0 => 0xfe93ff06eda32f29e37a9bc3da8dfe87b99b7f08b81bd132ae8b2317ab989b5c92f883ab85e85c638381e5777fb503087364ddb366c2c4d16502e0db63548af5292c55cc200bb9b715eddc0214543f840e7a6fca0c0f5fe5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x6c2a24298060151214c01a84a8a2600d435491300
  | 5, 0 => 0x6c2a2011800009100880000000000020053091200c89a828980350d1244c0000000000021a35051300001aa4890000151214801a26a0a260000500512016c28a4898060145244c0000a00a240295350513000000000001028d4144c00004212240000531092030000008080b6051008c0000a020a40200000000020028028900b50d5244c01b0a8804600d81541030000280289008000014440400a29224000005051201
  | 5, 1 => 0x1a86a8a260000531092030012a2890036095144c03004a8a26000000000000c028a48980001404148040c6a0a26018051491300
  | 6, 0 => 0x908080000000004000000000200500122000000c289000000002840c000000c202003504120000288609000000002840c00a218240600100412000000000001800510388000000000006000000000100000090808000000840400000242020000000001000a2071000000000000c006892240000000000010000000000000000404040000000006000589120000000030808000a008800000018820600510c1200
  | 6, 1 => 0x10818000001840c00000000000050051200000000308080000000004002881c400000000000300000090808000004840400000000060000006101000000000000000144404006a0a240000000000000002c489000000000000400000a2202000010910300000288808000001840c00608a24000000002103000000508080006244800000000c206000000210100000080808000a10480000000000000000010101
  | 6, 2 => 0x28028900000950408000000004206000010010100000010808000002840400000242020030491200000004888000000040404000021220600048062000000000000000d100880000000a220200000511010000005080800d510080000a800c4000000000000000000000080151008800006a80c400000189120000000000018000000000c0000004202002440e20000000848818009504080000000202020000010101
  | 6, 3 => 0x5081800100388000003082400000180a200000000308180000000000000000c2060000000002001aa2890000000008404000000c20600000021030029060900000d10288000000000004000480e200000aa081000000004040400a8082400001449120000000000010000004040400a880440000000021030000008080800000000000003004400000001210100122071000000603880000a88044000001810200
  | 6, 4 => 0x62081801513108000060804400000000e103000000000180000018404006098040000304102000000000000800000000000000000002000000e1030000000000800d414480000a292240000510c120000000288808000031040c000020020200000c410300000050818000000840400030144000000000001000246090000000000000000101c4000000000003000000000000000244400000001c202000480e200
  | 6, 5 => 0x808080000000000000021220600544c42000000000000800000000040000004206000000a101000000000180000000004000001c206000000000300000000018000004840400288044000035051200000a201100000000000040028804400005005120100000000000000a0388000060980400000000610100000050818000000840c006a0824000025041200000802090000041038800000001c202000280e200
  | 6, 6 => 0x1aa4890000095100800000000000200000000010000080080800d4144800002880440000344062000028a4890000051028800006a0a24000000000000000a2051000000000000400a800c400000000000300000010808000031040c000000c2020000109103000a2209000005102880000000242020000000000000000308180000008404000000420600058512000000000001800550388000000212206003040a200
  | 6, 7 => 0x801452448000000004202003440e20000000050808000014440400000000020015410200000000000000000414404000001420000058512000000000000000000084040000014202000000a101000aa0810000000018404000001c206000000000200000000010000004840400000000060000006103000000708180000028400000000c2020000891200002a201100000000000040003122400000000a103
  | 6, 8 => 0x24011000000014440400000a220200000000000002405100000000000040000000006000000e103001a82890000150304800000301c40000000000000000009080800d4144800006a0a2400005440220000000000018000000000c000000c2020054402200000000708180002244800000001420200000101010012a28900000d4144800000000c2020000109103000a205100001411448000020922400000000a101
  | 6, 9 => 0x308180041008800000021220600000000000001401100000101048000000000006000400a20000280489000001202880000030a240000001091030000c289000000042440c0000004206000484120000000800808000042440c0009014400000480220000182031000000000000400080044000000000003001a228900000002004000000000006000000a1010018a621000014024480000a88804000025451200
  | 6, 10 => 0x1452448000009014400000400a20000000288808000000000c0000212206003040e200
  | 7, 0 => 0x50800000000000c0000000006000000a101000000000180000018404000001c2000000000003000000000080000244400000000c2000000002100000000000000000038400000018820600000511000000000000800000284000000020200000000e1000000000001800001444000000000006000000210000000030808000004840000000a2202000000210100000000008000024440000001882000000012100
  | 7, 1 => 0x288800000000000000000000020000002103000004888000000038400000000420000000121000000008080000000000040000022200000000000000000050800000000000c0000014200000000000100000030800000000000c0000014202000000000300000000008000042440c000001420000000000030000009080000000000000000000006000000210100000050800000000000c00000000020000000001
  | 7, 2 => 0x90808000002840c0000122200000000000100000000018000000000400000a22020000000003000000808000000000004000000000600000000010000003080000003004000000080200000000000100000000018000000840c00000a22020000091100000000908000000008400000000000200000511000000008080000002044000000000002000000000000000288800000014440000000142000000000000
  | 7, 3 => 0x708000000018400000010a200000000e10000000050808000003840000000042000000002101000000000080000000004000002020200000121000000048880000000184000000000002000000a1010000001081800002444000000000002000000000300000488800000000000c000001420600000121010000005080000002444000000192200000000610100000030800000021440000000a22000000000001
  | 7, 4 => 0x108000000214400000001c200000000000000000050800000000840c00000242000000006100000000000180000000000000000000200000000030000005081800000384000000188200000009110000000000000000001840000001222000000000003000000308080000000004000001c20000000061000000001080000000000040000000000000000000000000000008000000000c00000202000000000003
  | 7, 5 => 0x80000000004000000420000000000030000000001800003044000000024202000001010000000608818000014440000000042000000000001000000000080000104400000000420000000000030000005080000003004000000000002000001010000000050808000000000400000a220200000411000000000000800001444000000024200000000e100000000000080000314400000010220000000c1100
  | 7, 6 => 0x28880800000284000000004200000005110100000000008000000000400000a220000000000000000008080000000184000000000000000010910300000000018000001840c00000a22000000000001000000308000000000004000000000200000000010000001080800000404040000014206000001210000000000000000001840c000001c2000000051100000006088000000008404000000c200000000e100
  | 7, 7 => 0x18000000000000000000000000006103000000000080000000000000000000200000911000000007081800000000040000000002000000e1000000068880000000000000000000006000005110000000000018000000000c00000242000000010101000006888000000028400000001c2060000000001000004888000000144400000001c200000000000000000080800000031040000000142000000000001
  | 7, 8 => 0x18000042440c00000a220000000000030000000000800000000040000000006000000000100000030800000000000c0000024202000004010000000288800000004840000000042060000000003000000000180000044400000001c206000000000100000000018000042440c000000000200000c9100000002888000000244400000000c202000000000300000000018000024440000000000060000000001
  | 7, 9 => 0x62880000000184000000024200000000e100000000108000000304400000000420000000000030000000001800000484000000000006000000e1000000028880000000000000000000002000000610300000000008000000000c000000000200000d1100000000508080000008404000000000200000021000000008080800000404000000000002000000210000000488800000003840c00000000020000000001
  | 7, 10 => 0x60000002100000004888000000040404000001c2060000000000000000000180000040400000001420000000061010000001080000000000040000000006000000610000000000018000004040000002122060000000003000000308000000000004000000c206000000000300000030800000004840400000822000000091100
  | 8, 0 => 0x6000000000000000000008000000000c0000000006000000000000000000018000000000000000000000000000001000000000000000000000000000000000000000000000000000800000000000000000000000000000100000000008000000000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_87 roots_87 8 s ws hint
  | 1 => checkCutEntry dom_115 roots_115 7 s ws hint
  | 2 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 3 => checkCutEntry dom_55 roots_55 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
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
private theorem z5_112 : ∀ i, 112 ≤ i → i < 113 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 112 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 113 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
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
private theorem z6_480 : ∀ i, 480 ≤ i → i < 493 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 480 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 493 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split (range_split z6_240 z6_256) (range_split z6_272 z6_288)) (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352))) (range_split (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416)) (range_split (range_split z6_432 z6_448) (range_split z6_464 z6_480)))))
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
private theorem z7_304 : ∀ i, 304 ≤ i → i < 313 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 304 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 313 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 25 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 25 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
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

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 10 := S_119.noCircuit

def isoMv_111 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_111 : Lower dom_111 roots_111 goal_111 10 :=
  lower_iso isoMv_111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95

def isoMv_123 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_123 : Lower dom_123 roots_123 goal_123 10 :=
  lower_iso isoMv_123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 1), (5, 1), (9, 1), (3, 2), (5, 4), (7, 6), (14, 6), (22, 6), (9, 8), (11, 10), (14, 10), (42, 10), (13, 12), (14, 12), (19, 17), (21, 17), (25, 17), (81, 17), (19, 18), (22, 18), (50, 18), (21, 20), (22, 20), (25, 24), (27, 26), (30, 26), (58, 26), (29, 28), (30, 28), (35, 33), (37, 33), (41, 33), (97, 33), (35, 34), (42, 34), (50, 34), (37, 36), (39, 38), (46, 38), (54, 38), (41, 40), (42, 40), (45, 44), (46, 44), (50, 48), (51, 49), (53, 49), (57, 49), (113, 49), (53, 52), (54, 52), (57, 56), (58, 56), (61, 60), (62, 60), (67, 65), (69, 65), (73, 65), (81, 65), (97, 65), (67, 66), (69, 68), (71, 70), (78, 70), (86, 70), (73, 72), (75, 74), (78, 74), (106, 74), (77, 76), (78, 76), (81, 80), (83, 82), (86, 82), (114, 82), (85, 84), (86, 84), (89, 88), (91, 90), (94, 90), (122, 90), (93, 92), (94, 92), (97, 96), (99, 98), (106, 98), (114, 98), (101, 100), (103, 102), (110, 102), (118, 102), (105, 104), (106, 104), (109, 108), (110, 108), (113, 112), (114, 112), (117, 116), (118, 116), (121, 120), (122, 120), (125, 124), (126, 124)]
def r1sG : List Nat := [3, 5, 9, 3, 5, 7, 14, 22, 9, 11, 14, 42, 13, 14, 19, 21, 25, 81, 19, 22, 50, 21, 22, 25, 27, 30, 58, 29, 30, 35, 37, 41, 97, 35, 42, 50, 37, 39, 46, 54, 41, 42, 45, 46, 50, 51, 53, 57, 113, 53, 54, 57, 58, 61, 62, 67, 69, 73, 81, 97, 67, 69, 71, 78, 86, 73, 75, 78, 106, 77, 78, 81, 83, 86, 114, 85, 86, 89, 91, 94, 122, 93, 94, 97, 99, 106, 114, 101, 103, 110, 118, 105, 106, 109, 110, 113, 114, 117, 118, 121, 122, 125, 126]
def r2sG : List Nat := [1, 1, 1, 2, 4, 6, 6, 6, 8, 10, 10, 10, 12, 12, 17, 17, 17, 17, 18, 18, 18, 20, 20, 24, 26, 26, 26, 28, 28, 33, 33, 33, 33, 34, 34, 34, 36, 38, 38, 38, 40, 40, 44, 44, 48, 49, 49, 49, 49, 52, 52, 56, 56, 60, 60, 65, 65, 65, 65, 65, 66, 68, 70, 70, 70, 72, 74, 74, 74, 76, 76, 80, 82, 82, 82, 84, 84, 88, 90, 90, 90, 92, 92, 96, 98, 98, 98, 100, 102, 102, 102, 104, 104, 108, 108, 112, 112, 116, 116, 120, 120, 124, 124]
def mpG : Nat := 0x7fffffffffffffffffffffffff
def pool6G : List Nat := [137977921601793]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 5
  | 6 => 81
  | 7 => 394
  | 8 => 418
  | 9 => 102
  | 10 => 11
  | 11 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb146c191ae7e5e0e72a3585b5f19364047d81a2d
  | 6, 0 => 0xa54f0d10a41833c19ce84a7892ce17be905279678ed15f158ec6662c8ab3b0c987c07c3a83a146567f0ad2bc7aec121774e6cdd272c3e891714b872e70dd37de6c3b77e0683d2e0e605a8ce45c4ef3855bb3536258c7f141573ee43755863d34557a44fa4e3e303946eb299245db5dc3447b463b42ee880b40037f1b3a4399b03a2af4cd38b6db8035b6c58431ee95e93000a8872b06eb72295d88a327d0ca7325b8f6752516eec624e5c18321276fdf20d04d9220cf3ee71fb74acb1f97236f183b763b15fe0e2513ff5f5c1272a12c11db4c780e494a180e25df770e109cd50bfe6ed7077ab5dc06ca44500567e9c3054e15ad053d86200428796802527d30
  | 6, 1 => 0xf1e0b6f1e90abbd0da230872d686a83cd3ac9289cc2d7f1acaac64c8c813490dc6868addc677777dc57ef7abc001035dbe74452dae9eee44ac8e44b3ab018683a9923f66
  | 7, 0 => 0x15179ff314eeda7314d3261f147f90b71434a0501413a9cf140e8ff113a9910b137c3c37131628f611f1103e118cacdb1111ef7d10f6dd1010c5469f10837b4b0ff01e400fa9371d0f8d848d0f1340b40eefd8830e69da4e0e1cafef0deba5020d8682840d33443f0d055a430c41f9060bd0f58f0b7acf2a0b736bfd0b1fea110afd0f320af9011f0af3aa8c0adf1f010aa9374f0a9b79940a19c55309b27aa20966a87608eca30b08e4976008d9536f07f6e68107e1699d0796f16d071fdf7c070d34ae06c76dda0657949e063e23a5060a6a3f0602cfdc056bd96e054c9223053f703004d2b4ed04327bd903902b9301e7db8e00b4360300a969930036d261
  | 7, 1 => 0x2f0140912ec1c28f2e93880f2e4f84ea2df7d7e62ddb2bc12d5563142d00c7f02c825df92b3177562b0c76bd2adfeaae2aa8fada2a7004f828c6a2dc2888ef37284ababa271af4ba26f8705726da7c19267ad6da26236fe6258bd4d225377efc2534a07c24ecb1e924b59fb0238972e323666df7229a43c422916d86225dbf48220ced4a216cf48b210de88a202ad01e1ff9a2db1fea54cf1fba47b91f073f431eaf0e4b1e7aeaea1d8004991c3d297c1be3203f1bc881701bbbd6bb1bbad0961b5428471b20c9651aab04c71a87fe141a85193c1a7de9fb1a686d171a670aeb1a33a4eb1a1ad8bd1941ce5d18a6e6bb16b97f5316545588160792da15b8a55f
  | 7, 2 => 0x512ec80050bb992a50992d6e50362e984ef12ea94e9993f24d49ebd54b7bb9504b5369a74abf7cf04aaa8d754aa6b8df4a4523414a380863493fe87548da676e4678f983464f34ee461b2e3245fe820d45cb95c54542440445384d4544c7a8be447c5e9a446cccf24148c60941412d7e410b1ee440c821be4055b7873ef5c6ba3daf2b1e3c5a87423c1788633c02452a3b1760733aaee5b53a8c439d3a3412a5395f12343901da54382389fb3812d84c37bba3f637928db2370980f336a5cdbf3697578e360a1d9635ed717135d2d21735488f98353412d73518710034c06a18349e545533777e9332bb408a32a63d72312550723101ee642ff6b4f62fce654d
  | 7, 3 => 0x7df8d90f7dc0c5337d6d98b07d3153377d1c33317d0616517ce624977c10c3197ac10a207a9a57627a1eb414798a30d178576d7077e4913a775c4dc675cf8f96755cc90275438f9d74c118d9733cb79e726bb69c70f376b3708f08146fd6f4c36faab53e6f66ef856f4112b36f0ae9546cefbecc6cdcf4176bc43f606ab1a2e169fada066989bf9f67fb6fa367dc0ae867bd1a2366e77c7065c4767764964138641fb23262087e0e6169dc14603bb3735fa34c885f7e42df5e6c73395c90233e5c16e1f85a55f09d5a54ae7459250d3e57aea14c5640abe1563a71d255f5de7055044cee547ccfcc546a8df25425533753a428c751ef50a651ec8fa45138b716
  | 7, 4 => 0xb4c28420b2721ac4b24856f3aff36e3eaa24a704a923d7a4a9214d89a8dcc809a50cc239a3dd0e02a30e6f36a1aaa4e4a19f7c2aa1319134a0f071e19f2c15199e79b6299d6c6ac49bd683339b471e819a4e9eaf991e1e67986b28f197f00d5597c0009797545d2c9655c48f962fb42795ee9fa195e41b7f9590eefc94d644cd941fb49b9414379f940ae1cc9371633292f8dec291e912f391560a88907fdc898ed406f38d4b6dfe8c11344b8ab9744587db44c6879162b18681be92857fde608531dce384218abe8416769f8403dda8837b9216825df83d8231b8b881f633e5816f21448071db488057644d7fff61347fe279cc7fae368a7f620f797e4b42da
  | 7, 5 => 0xf297ab95f1910b3ef00e8255effe09c8edf065fced9f290de899ea5ee85b1d81e7dad2e7e6ca1df6e69e7a5ae60d7f5ae508af4de2d40898e19d2f49e10dc553de97ca1fd9ceaa54d970eb3ad7e42d0ad722c14ed7222434d6ddd8a0d6a5fff1d4a592b2d36c7f49d1bf2132d16bf4afd11892c7cfef3d52cf19ca44cec073e1cdc849cecdb093dacd4ea7f7cce90e02cce7e3c9cba89c1ecac62f30ca0ab7ddc8c377bdc80f283bc63c27dec5c04620c436d9a3c21e8f38c001035dbffc9071bff17c52bf8eaf8ebf7f45c4be74452dbd83ba4abbda66e7bb7bfa2bba902d61ba71d717ba620a88b9417a6ab7b32a6eb793c5b3b6f440cbb648d746b5f9b9c7
  | 7, 6 => 0xfe590cf2fd76d1cefcbd3ab5fa61d661f8db926ff8a21ac6f7cbb805f76d9d04f64ee2d3f59ee5eb
  | 8, 0 => 0x22ab29c1213bbbe82106d94a20e50a081f7a521c1f49472f1f14ca451ee62aa71e91d2151d5dd9a51d25394c1c521e9a1bcbf8491bb05dac1b9d40251b5428471ada9ad71ace29111a07b38819d040e319c2efa3190d521b17d5f78f17d3959d172c750b15dd7cac15241e12143fd8ea13d1be3e13a9910b124b7a4c1211d83011811c6e10e72f6710a841ff0febe2800f61a71d0f03b9a90dcb36fc0cbb5c920c7269340c297fb40bd927f70afc8cc00abd18750aa9374f0a03b9db09295a3208cb3f3108a429e80894017f0847259707f6e6810796f16d0773eec60657949e060a6a3f04c65bfa035679320319aca502bd309902aad2c5015204fd007e73cd
  | 8, 1 => 0x446cccf244222b4a43bde43343945d8e436973a043508e25434123f7428dbf0f4269314d4257b07542315828420d747541063c8740d45cfb40c821be3fdb8a163f2839c23cf1b6e73c993ef13c5979803b49a9563a7f129e389842de385612843812d84c3716268236bd59e2365f9f313627164e3547f3fd34c8e3193472f38c32a63d723279fded3255c9aa3221ccf531437d7a3136e0b930e688fc305c70f030458e942e93880f2e4d59812df7d7e62ddb2bc12d999d292d937ddd2d1978e82b551af72ae32cbc2a5cfb0929a39c6f294d209f28e7c8982874ea4026eefae126bef7aa2691568d25a4d5a8258bd4d225701f5524191f2c238972e32342d547
  | 8, 2 => 0x67743b4b6687a20f64a0b8c863efaefb6379bf8863716d6462a0d6a661fb5dc86054b354603bb3736005006b5fdbe1125f7b6caa5f1961e85ddcb4cf5d62aeae5d1256f15d027a775c2a23ff5c09fcb25a8e90f65a7927765a25d20559805491595404a158d7edb75898219f570d3d6c56ebeacc56a92ec455ae4e7054f034c7549477ef547ddd8e545d2c5c5425533751ac1aa85182c0295138b7165109bfc85072e5bf4f90b1244f2625294e8cd4214cd590e14bc3accc4afbee4d4a7b76fd4a0510014999d4f84918823748ef991048da2cb748b154f1482d44114804856747b42daa477ff63c4767bfc3474b139e471d987345fbf68245590499448018be
  | 8, 3 => 0x8cd8df008c9813f08c32a5758b6bb6d78b18216f8a5c8ea98a08e65c89b2bcda88c6299d882a7974872515a386ca8c49868ba9dc860ae40884edd7e78416769f83dbebf48323c83582f89e268291fd0d820d847581c8f638818c3b4480ee9b847ffd495f7fef69787f620f797e762fa47e36f3d87e05144c7dc0c5337d6d98b07d4b38a87cd133b37c10c3197bf9df4d7bc322bd7b6b45a57a7fb75d7a637a4179fb3ec578eb645b78806c46783014897727bc42749e12297395b9e27357cd9f724cc6ed70abe6b3709032a9707ce30d704df93f6f8680fb6f122c946f0101fa6dedc56b6c3776a36c07580b6b8a619c6989bf9f6891724567dc0ae867d20918
  | 8, 4 => 0xb2f65a3eb2f317fab0e37813b090e6b7b07f2985b036dcd8b02216d1afb0ccd5af5d6f9aacb7fd5cac6b385cab58fad0ab0ca72dab0b0affaa62c1cdaa26b892a9e08a51a9c8cb1ea9b131a3a80fd121a7ad3b94a6cbc960a5b70c88a58229eaa566093ba46c77f8a23c28d2a1ce44a1a19eebf3a0aa76d99f361d509e448eec9c93b0129c63f9b69c3e0e2b9bc409369afac34c9a29e32299f209fd99518fc39902dade98d03d0297a9dec796dd808d9608a50895df96b49580aaf694d9344394b1d87e9437d38993f3f9559253614e921b2c0c91e912f391560a889143957f90f0952e907fa1d29058e341901df0a68f65298a8edcd1f98e7e0bb78dcd5104
  | 8, 5 => 0xec72e51ee9a9c4c8e9044754e892f6a6e85b1d81e7dad2e7e7d174d8e6e867dbe553224fe51883fbe508af4de4ddf2e5e1611ac4e150c7e6e0936abee0431301df1ce455de97ca1fdda9e386dd568e15dce71f3bdcb110a1dbea6040da44b1fdd8bd2f75d7f366c1d722c14ed6824714d62382e1d51ac2fbd40ae891d3104e05cdeeaea3cdb0a7a7cdb05923cd787ffeccd3028acc7fd607cbcf7944cba89c1ecb04db74cb031eaacafe0855cac62f30ca4ff8bdc78d45fac4a1952ec20481b8c0d4ca20c063a17ebff17c52bf5230eabf26f465bd65b4a8bbe2b443bbaadb1ebb421c67bb055daaba9b00b4b92198a4b7c31285b6ee483fb4c32c4cb3748505
  | 8, 6 => 0xff6e6a5eff6887a0fc186f18fbc8175bfb443382fb19fa20fa966bf9fa61d661fa587852fa1a7c98f9de735df9bc58edf9882daaf92ee7e0f8db926ff84ee267f83614fbf6c675f2f683842bf67a0dc8f646c742f5ad5f46f424ab8bf4062968f3dca2c3f398d35af1910b3ef11ca230f027118ff023cf4bef707ef7ef38141bedafe0d6ece18426
  | 9, 0 => 0x8d9ed34a892ce3b586ca8c4984762588826bd2847eb1fcf27e0c7f7e7df89e587dc0c5337c0430ef7bf0e153724cc6ed707704156c2af978650b7181607f220d5cf92bd157071c3855ca6f1f4999d4f844fa1db3431866bf4231582841063c8740c7e7073e25d6b23c5a87423bba9d363aaac2cc376d5ad8366502913553e8c13255c9aa2e4d59812d35ae4d2cc59c1c2c59084e2b6555b52a4383fa2812935527700177273b1ed9238643e1224ab55921a537e51cf51ab41c4f9d401c1abaa21b676a4e13b9b29911f56dd80fc3b1df0dcb36fc0d4abfac0d25b9880a6e173a0a39349c09e36e63074f616d06f173f9053879fc04dcbd2402aad2c501f78271
  | 9, 1 => 0xfb443382fa747cacf55ceb7ef4062968f3b5d1abf11ca230f0c94cbff023cf4be85b1d81e5a8a3eadaa5403ed51ac2fbd051e180cbf8a2e1c71efc48c625c1e1c23db30dc1c961a3c1947f05bbaadb1ebb055daabaf17c84b995bea1b7df36a2b29f7debafb0ccd5ab623f55aaa0bd87aa2ddf2fa923d7a4a8249728a77f19b4a025d6c49f80595099f209fd98f5a3e59821e4cf90bdf752
  | 10, 0 => 0xd292fa8ecd3d5fe9cd087d4bbe137c31b398956eb2f317faa11191f46bf32053586cdc5d506e1bf92efa4227
  | 11, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffffffff8f8f8f8f8f8f8f8eeeeeeeee8e8e8e8eeeeeeeee8e8e8e8aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000ffffffff00000000ffffff88ffffff88ffffff88ffffff88f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaaa88aa88aa88aa88
  | 0, 1 => 0xeeeeeeeeeeeeeeee0000000000000000fffffffff8f8f8f8fffffffff8f8f8f8eeeeeeeeeeeeeeeeececececececececffffffff88888888ffffffff88888888ffffffffffffffffff88ff88ff88ff88f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 2 => 0xff00ff00ff00ff00ff88ff88ff88ff88cccccccccccccccceeeeeeeeeeeeeeeeff99ff99ff99ff99ff99ff99ff99ff9999999999999999999999999999999999ffffffffffffffff000000000000000066666666666666666666666666666666ffffffffffffffff8888888888888888ff88ff88ff88ff88ff88ff88ff88ff88
  | 0, 3 => 0x70707070000000007070707aaaaaaaaaaaaaaaa888888888888888855555555555555555555555555555555ffffffffffffffff9999999999999999cccccc88cccccc88cccccc88cccccc88aaaaaaaaaaaaaaaa9999999999999999ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8
  | 0, 4 => 0xffaaffaaffaaffaaff88ff88ff88ff88eeeeeeeeeeeeeeeeeecceecceecceecc07070707070707070707070707070707eeeeee88eeeeee88eeeeee88eeeeee88eeeeeeeeeeeeeeeecccccccccccccccc0000000000000000ffffffffffffffff33333333333333333333333333333333ffff8888ffff8888ffff8888ffff8888
  | 0, 5 => 0x7777777700000000777777771111111111111111111111111111111100770077007700770077007700770077ffffff11ffffff11ffffff11ffffff11ffffffffffffffffff11ff11ff11ff11aaaaaaaaaaaaaaaa00000000000000007777777777777777000000000000000000000000000000000707070707070707
  | 0, 6 => 0x88888888888888888888888888888888f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f111111111111111113333333333333333ffffffffffffffff1111111111111111ffffffff11111111ffffffff1111111155555555555555556666666666666666ffffffff99999999ffffffff99999999ffffffffffffffffcccccccccccccccc
  | 0, 7 => 0x2222222222222222ffff0000ffff0000ffff3333ffff33330000000000000000333333333333333377777777777777777777777777777777bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb222222222222222222222222222222225555555555555555777777777777777766666666666666660000000000000000
  | 0, 8 => 0xaaaaaaaaaaaaaaaaffffffffffffffffdddddddddddddddd0707070707070707000000000000000033333333333333330000000000000000dddddddddddddddddddddddddddddddd44444444444444444444444444444444bbbbbbbbbbbbbbbb0000000000000000ffffffff00000000ffffffff22222222
  | 0, 9 => 0xeeeeeeeeeeeeeeee44444444444444440000777700007777000077770000777733333333333333332222222222222222ffff0000ffff0000ffff1111ffff1111f0f0f0f0f0f0f0f0f8f8f8f8f8f8f8f80000000000000000bbbbbbbbbbbbbbbbffffffffffffffff555555555555555533333333333333331111111111111111
  | 0, 10 => 0x77000000770000007700000077ff00ff00ff00ff00ff11ff11ff11ff11ffffffff11111111ffffffff33333333ffff0000ffff0000ffff8888ffff8888ffffffff00000000ffffffff33333333ffff1111ffff1111ffff1111ffff11117777777777777777444444444444444400000000000000000077007700770077
  | 0, 11 => 0xffffffffffffffffaaaaaaaaaaaaaaaa00000000000000008888888888888888ff11ff11ff11ff11ff11ff11ff11ff110000000000000000777777777777777700000000000000005555555555555555cccccccccccccccc44444444444444440000000000000000eeeeeeeeeeeeeeeeffff0000ffff0000ffffaaaaffffaaaa
  | 0, 12 => 0x770077007700770000000000000000bbbbbbbbbbbbbbbb111111111111111177777777777777775555555555555555ffffffffffffffff444444444444444422222222222222220000000000000000ffffffffffffffffeeeeeeeeeeeeeeeeffffffffffffffffffccffccffccffccffffffff00000000ffffffffaaaaaaaa
  | 0, 13 => 0xccccccccccccccccddddddddddddddddeeeeeeeeeeeeeeee8888888888888888fffffffff1f1f1f1fffffffff1f1f1f100000000ffffffff00000000555555553333333333333333777777777777777755555555555555554444444444444444ccccccccc8c8c8c8ccccccccc8c8c8c8bbbbbbbbbbbbbbbb8888888888888888
  | 0, 14 => 0xffffffffffffffff2222222222222222ffffffffffffffffbbbbbbbbbbbbbbbbffffffffffffffff3333333333333333000000000000000044444444444444448888888888888888bbbbbbbbbbbbbbbbcccccccccccccccc888888888888888800000000000000001111111111111111aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb
  | 0, 15 => 0xaaaaaaaaaaaaaaaa2222222222222222ffffffffffffffffffff8888ffff8888ffffffffffffffff7777777777777777
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xe12206855180c58202a1018b140544880e182a8406080805
  | 6, 0, 0 => 0x80c80a024d8609164010161824402284d860910089136080c582021582031608c9d60824402385182031608d856082440232698709106429860824402283d82092e08b0560824a82284d8209100890f6082480a02458609200808f6
  | 6, 0, 1 => 0x80d382321582092008913608248024c1582201005293608401240a4d86201008091644104880451910412201126080c802461586031608c85644304900405872010280936080c5820a8586202008093612203990a7d8609100809e6
  | 6, 0, 2 => 0x82480a02a98209102919d61c24807321582201029713608241230ab5822c5608c856088040a02a982091008929608244022c79870910642a8608248014a4d8209200809e6082440228458209100889261824802024582092008a136
  | 6, 0, 3 => 0x82480a46158609100919d60824436284d820910280986088040a4615820910282b56082440228d199891008a136082480a02c182091028b056182440a461582091008cb266224402284d822010280b06082480a5c4d8488048c2af6
  | 6, 0, 4 => 0x44104901405820916405016082440224e186092028093618804024615860910082b5608244026051820910098126082480a023d8490040579360824402284d820910089136188040202c182091008a2a6082440224a9820316080b76
  | 6, 0, 5 => 0x2091008b396
  | 7, 0, 0 => 0x662440202dc9b8412205190b15c2201008c9d26e3048804642c47082440287089b84122053b0a4dc22010082a154e104880464ec1780244023215fb84122010146ddc23e1008c9d7ae10488140428f708244020245e38c12201016015c60904642ad26e1048804edd2a7
  | 7, 0, 1 => 0x44110080405bb8412201199475c70910280b726e104886cdd7137082440292750b8c12401016e4dc2091008ea190e3100804642aa7082440a3214c384122051d424de0091008c8526e10488051cea1708244028c64eb8412401193aa9c60910082a126e1048b04642ad7
  | 7, 0, 2 => 0x88040232147b8c12201300a85c20910d8c8568e104880451b93718244023324eb8440201303275c209100a1b084e1048804c02cd708244026e489b8c12205193a4dc24c1008c8526e1048896642c77082440228b89bb31221b190a4dc209200808554e104880405bb47
  | 7, 0, 3 => 0x93040260642b8412201190b45c60910080916ee104880405e29708248023215eb8412401190b41c2091008c9d9ee1048804edd13708201190b39538412205190aa5c22004642ad26e244020a85793708245900405bbc012201303215c609102808526e1049004157137
  | 7, 0, 4 => 0x82480232749bb312201190aa9c209100809e6ef4df080464293708244026eb9538412201460a85c20920082a154e1290804642b47082440202509b8412205054311c20910d80b726e104880404913708f84020a85ebb3a4201190a4dd1041208c855ae1290804dd7137
  | 7, 0, 5 => 0x88040a02149bd512201233215c2541008c858ee1018b04642b7744104900405bb8412201439309c60910282a126e3848814642aa718248023215538440205193a4dc209100a50542e10488050dd937088080202dc9b8412201197275c209100983b74e1048802dd2937
  | 7, 0, 6 => 0x9604023324eba01008c855e4dc20920080b00ae1048804750bd70960402331ceba2082440a0215c2091008c913ae3100804c0c85708244071464eb8412401190a3dc21004642d726f4c48804642bd708248026064ebd37c201303215d10412205193ae104d604642937
  | 7, 0, 7 => 0x8201303216738412201593275d9891008c8526e104880415ca1708244026eb89b841240105424dc20910d8c8554e10488147611370824802321623a212201190abdc00412205230ac1048804582bf7a62440232749b8413581303215c209101c5010ae129086c642937
  | 7, 0, 8 => 0x8244022cc02b8412201306eb9c209200980542e10488050d19d7188040a32149b8412401199275d104122050542e104880404f21708244026076d38412405193a4de98910098193ae1048804642b4708241190a456b844020505424dc2202008c8554e1048832152aa7
  | 7, 0, 9 => 0x82440a3244eb8412201016e4dc49004642af26e304880e28c85708248020245bb8412201193d6dc70910298190ae3049004c0c857443048814642b84b0201058e85c2091008c9d52e1048804148a17082440714150b84122011d423dc209202808526ecc48804c0c857
  | 7, 0, 10 => 0x8244022c16f3891008c8522bdc2091029bae26e10490141509370826eb632149bd312201300a85c20304642ad26e3048804750937082440a46642b84122010160ddc209100ac8542e1048814042917082440a02dd53841221b190a4dc20910080b7b8f0048804642bd7
  | 7, 0, 11 => 0x82709004642b84122c80a3215e9be1008c857ae1048814148a17182440232154b84122013c244dc220101c5190ae1101004c0c857082443032152be012201190b25c20910082a152e882201028c857182480a32149b8412201193cfdc209100af9e42e104886cc0c857
  | 7, 0, 12 => 0x82480202749b8c40201193a4dc2091028c853ce1048804642e5708244028c750b8412201460b69c20910080b792e3048804150c4708244023a860b8c12205190a45c20910080c76ee1048804642e47082440232771b841240105844df0091008b190ae104880588c9e7
  | 7, 0, 13 => 0x82440202f1538412201233275c2091008c9e74e1048804642dc70824402327a4b801824402461582201028c8522e1048804582bd708201193b389b84122013b7511c20904642adcee1048804642bf7441049014642b8412201190b99d10c12201193ae1048814058377
  | 7, 0, 14 => 0x662440232147b8412201113a85c2091009bae1ee3848814042937082440202ddeba218244020a85c209100a1993ce104880464eb471c2440a32749ba208244028709c23e1008c853ce1048804f1713708244028d0e138c4020105424dd9891008c9d26e0022010280936
  | 7, 0, 15 => 0x82443632749b8412201190b25c20910080bc26e1048804642c87182440202148ba2082440276e9c60910080b754e10488048c2a17082480a32148b8e12205690a4dc20910291856ee30488046489d7082440232174384122013b7505c209100829426e1048804149137
  | 7, 1, 0 => 0xaa244023215ab844020501324dc20910298190ae1048802152937082440260175b84122010542d1c70910282a126e3048804dd713708244020265cb841220c9d4a4dc60910091990ae1048814642dc7082440233275380082480a024d82091008c9e3aecc48804150937
  | 7, 1, 1 => 0x80c58232149b8412205190b1dc48804642c7d8e104880518eda7082440542949b8412201053c85c2091008c9dc8e104886c150937080c80a32149b847c201190afdc609100829142e104880405bc4708244023a854b841221b190a3dd10c40201190ae10488040583c7
  | 7, 1, 2 => 0x1c2440714642b8412201193afdd10e12205190ae104881405b8f712201016ebc9b841240501324dc60910080b06ee899891008c8571c8040a32149ba208244026eb9c2091008ce53ae30488046429e70824402337dcb8412205190b25c20910280bc26e104abba08c857
  | 7, 1, 3 => 0x8244028c64f38412201116eb9c20910080ee6ee1048804150bf744104886c642b8412201303275f68910d8c8526e1048804172a1708244023370eb841220105c885c209100918578e104a72008c857188040232148b842008c859c4dc209100b11e42e10488048db9d7
  | 7, 1, 4 => 0x182440260642b84122011d42d1c2091008cf07ee002091008913608248190a949b8c12201190b71d9891008ea126e1048804582b770824402dec02b8412201193b21c209100919d42e1048804790ba708244020b710b8e12205190a45f0581008c858ee30488048c2b77
  | 7, 1, 5 => 0x82440233282b841221b1d424dc2091008c9d6ae1048804150c8708244028c67538412201058e85c209100a3190ae104880406cb770824402327b8b841220105d085c2091009dbac6e104880415bb57082440202f07b8412201163275c004122011426c310080404c937
  | 7, 1, 6 => 0x8244023215cb8412201190bb9c2091008c9426e104880464913708244023275eb8c12201016e3dc2091008c859ee104880464f2e708244022c150b8412201016ea5c6091008c8592e304880405e137001018b04642b0c12201190b1dc2091008f1d42e104901405b937
  | 7, 1, 7 => 0x8244028709538412201593215c209100918574e104880467985718244023215eb84122016232e5c20910082f27ae1048804642917082440232747ba2082440202f1c2091008cb97ee104880594ea1708244020264f38412405190aa9c6091008c9d54e1048804772217
  | 7, 1, 8 => 0x20920298190ae104880509d13708244026ed173841220105423dc209100981d42e10488050d1857082440261c8eb8412201300b69c209100a1e484e310080405b937
  | 8, 0, 0 => 0x8244023216d1380824402337c2bd80824402c46429e8082440a32dce93800104880518c9d7003048804150937082440202c1b93800110080464e9370010488050e113708804023215baa8082440202c0c9d8082440232150bd80824402c405b93808244020add093808244023215bc48001048814642917
  | 8, 0, 1 => 0x44104880414ea1812201190add793808804023214893808244023217a13808244026065d858182440260642b78082440202150938082440202179138082440202642c48082440a3215e138082440a0215b938082440232164c2808244026015ba1800104880524ea17082440232de49d8082440233c8e938
  | 8, 0, 2 => 0x824402327612a8082440a0add093808244026017aa18082440232f1d13808248023215baa8441048804642ae808244026066f9d8001048804150c17082440232172138082440202c02a180824402026649d80824402c464f1380824402321508f8001048804edd13708244026064ea18182440202642938
  | 8, 0, 3 => 0x82440232164da800886091008c8571824402321509380824402466429d8082440286661138082440232166938182440a3215b9380010490040429370824402327724280824402321751380031008046429370824402c4c0c9e8082440260642db808244020bc90938082440246642b5800104900464e937
  | 8, 0, 4 => 0x82440260642bf808244023216e1380824402617c2a180824402337e49d80824402617c2f2800104880405baa708244026e85d13800104023216713708244020ade11381824402337c29380824802321489380010488046489d7082440260642ea808244023324ea18014c48804642bd708244023215f938
  | 8, 0, 5 => 0x1048804642b470038488146429370824402c4c0c858003049004642937082440232150c18082440232f0e938082440202dce938088040a3215b938082440233d8293800cc48804642937082440232761138001048804dd7137001049004150937082440232164db808244023215d2a8082440232edd138
  | 8, 0, 6 => 0x1048804750c4708244027615b93808244023a85713800304880464291708244023214f3d808244020215b8f8001048b2008c857082480202642938001048804148a17082440714642b7808244023214f1d808244026064ec28082440286642aa8082480260642b7808244020215e138441048814642b78
  | 8, 0, 7 => 0x1048804058377182440232dce93808244020af10938082440276150aa800110100464293708244020a85d63800104883215293708244020264291808244023278e93808244020265baa80010488046429e708244020264e8f808244023215d13808244020b09093800104886c64293708244026e750938
  | 8, 0, 8 => 0x8244023215ba98082440286642938082440260642ba8018048804642c77082440260642c9808244023214ee4808244023324ec2818244023215e13818244020215b93800882092008c857082440232dd7138082480232150938082440a6064293808244023276d138082480a3215b938082440232ece938
  | 8, 0, 9 => 0x824402021508f800104881405b937082440232772138001048804642e47082440286c0c858082440232148a1800104880588c9e708244020add0c48082440232148f28082440a32148b7808244023bd5093808244023217b9380824802337c293808244020364c85808244020275093808244026064f1d8
  | 8, 0, 10 => 0x441048804042b7808244026014f218082440202150c4808f840260642938082440232775138441048804642c2800882091008ea1744104880465b9d808244023215ebf8082440232163c98082440232750c480824402337c2918082440232163de818244020add0938082440232ec2c4808244020a790938
  | 8, 0, 11 => 0x824402c464e93808244023217c13844104880404c9d808244026e761138082440286642c9808244020b6d093808244026064eea80010488048c2b770824402c4642bd8001048804642bf708244022c642c7808244023324eda80824402be750938082440260ec2a18082440202c0cb78441048804642bc8
  | 8, 0, 12 => 0x824402321649d844104880465d858082440a3214e9380824402321639d8443048804642b780824402c4c0c9d808804023216713808244020a866938082440a0265b93818804023215b93844104880415ba18082440232ec2c180010488048cc9d7001048814642aa7001048804642dc708244020af21138
  | 8, 0, 13 => 0x8244020a85d2a808244027685d1380010488048c2a1708244028615713809e500804642938082440246642b78082440233c029386624402321571380824402c41509380824402c4179138082440232148bc8082440202148b78441048804042a1808244023245b9d844104880464ea1808244028664eaa8
  | 8, 0, 14 => 0x8244020245b93800104880405b8f71824402606429380824402606780580824402c4c02a1808244020215d1381c2440a3215b9380824402787509380824402ec15093808244023214f39800104880464f1d708244023215a2e808244023275d13808244023b090938001048804642c9700104880405e137
  | 8, 0, 15 => 0x82440202642b4808244363215713808244023217d138182440232148b7808244023215e2980824402030c293808f84023215e9380824402321489e8662440202642938082440202dd713808244020a45ba1808244028664e9380824402028cc8580824402606649d800104880458c857001048814c0c857
  | 8, 1, 0 => 0x8244020a750aa808244027675093808244020266113808244190add293808f840260642bd800104880414f21700104880464ee4708244023214f3780011f080464293708244020b25093800304880405b937001048804642b5708244023215d448082440286c0c9d808244023214ebd808244028c642938
  | 8, 1, 1 => 0x8244020265b8f80824402026429e80824402321572a8082440232ed713808244360264293808244023275e938001048804642bd70824402861509380011f0804c0c857082440260150ba844104880464ec2808244020265e1380824402331e49d808244028cc0c858082440246642a18082440232175938
  | 8, 1, 2 => 0x82440260642f1818244020265b938082440260642b9808244020264f13808244028c642c9808244023214ec48008820910080b77082440202dd0938082440276150c48003048804642aa708244026064ebd808244023217893808244023215c9380824402866649d808244023214e8f808244020a87b938
  | 8, 1, 3 => 0x4410488050cc85808244023215b9380824402337c29e8082440233c02bd808244028d0cc85808244026014ea18082440202c0c9e8082440232157138082440232148dc808248023215693818244023214e93808244023214f2180824402037db938082440714642938441048804642ba808244020265d938
  | 8, 1, 4 => 0x1048804048b77441048804ec2a18003048804c0c85708244028c6429d844104880404cb78082440286161138082440260750938001048804c02a17082440276150c18082440260642b78001048804c02f270010488046639d7082440260642ae808244023215bdc8082440260150bd8082440260642918
  | 8, 1, 5 => 0x8244023a85d1380824402466429e8082440292750938001048804164a1708244023215bc98082440202dde1380824402de642938001048804163a1708244027615d138082440232163b7808244028c64e93800104880518c857082440260642f580824402030ce93808244026066f9e808244020b24ea18
  | 8, 1, 6 => 0x8244020a85d448001048804642b970824402321612a8001048804750aa70824402321489d8082440232dceaa808244020a87d138082440202648b78082440232ddd138082440202642c9800104880464ebd7082440286750938082440202642c78082440260642a18082440260642f2808244028cc0c9d8
  | 8, 1, 7 => 0x824402337c2c98001048804150bd708244023215bbd808244023244e93800104880464291700104880464e8f708244020264eaa8082440232164a1808244020add7138082440232163a1800104880404c9e708244028c6649d808244023217242808244028665b93808244023215e2a808244020215baa8
  | 8, 1, 8 => 0x8244020a750c480824402321570f800104901464293708244023215a138082440202642bd808244023215e138082440232ec2aa808244023215d63800104880564c8570824402321611384410488050cc9d8082440232dce93800104880464ec4708244020add0aa808244028d0cc9d8082440232757138
  | 8, 1, 9 => 0x82440260642bc8082440202c02b7808244020264e93808244020a4509380824402867611380010488041508f7082440202150aa8441048804150ba8082440202ed093808244023215b8f800104880466f9e7082440260642c28001048804c0ea1708244023217abd808244026065b9d8082440232750aa8
  | 8, 1, 10 => 0x8244023277a93808244020a857138
  | 9, 0, 0 => 0x1048804642a1890002091008c85b64e00041220105ea849c000824402337ce938001048804042a12700020910098190a7a020910080990adc9c8000882091008c9d700104880464ea1270104880404c855c4e4004122011976149c0018244023215b9380010488046429e2700020910080990a3e000412201056e849c00001048804150c47
  | 9, 0, 1 => 0x1048805898190b0002091008c9d844e000412401190adc9c041220101337c2939000020910091990ae1048804642f5424e4004122016232149c0412201303215e939008820910080990b0104880404c85424e420910098190a749c800824402be1509380824402337c2b72720002208244020a85c02208244023215bc0412201190add0939
  | 9, 0, 2 => 0x1048804642bd270002091009d85424e0004122010132dc9c000824402866429380010488046429d5501048804642b7784e400008244023214f38008244023215d138001048804642c927010488050cc853a4e4000082440202dc9b841220119be1509390824402337c2f2272002091008c8522de0022082440232150c0412201190b24e939
  | 9, 0, 3 => 0x2091008c9d54e1048804058190a4e4004122014332749c041220162026429390824402337c2db272002091009805424e020910098190adc9c8008244023324e93800002091008c8592e0000412205190a4dc000082440232163b800824402321649d8082440232ec2a12720020910098193a4e000412201303215ec000824402606429d8
  | 9, 0, 4 => 0x1048804642a15500000c12201190a4dc20910080990a749c80082440232157138001048804642912700020910080990aaa02091008c8542e89c80001048804c0c9d700104880414ea12701048804642b73a4e400008244020a85538008244023215baa800002091008c857ae104880588cdf0a4e420910098190a849c8008244020a85d138
  | 9, 0, 5 => 0x2091008ea126e002091008cb73a4e0000082440232148b8412201190a761139001048804c0cdf0b00020910098190a86020910098190a789c800824402321791380824402337c29d2720020910080b03216000412201190bd49c004410488046429d808244023214ea12720000412201300a85c00412201303215bc000010488046649d7
  | 9, 0, 6 => 0x4122010132749c0412201190a45b9390824402c4c0c85272002091008c85784e000412201010adc9c00082440232161138
  | 10, 0, 0 => 0x824402337c293800882091008c85708244023215093808244020264293800104880415093708244023215b93800104880464e937001048804c0c85708244023214e938001048804642aa7082440260642938
  | 11, 0, 0 => 0x1048804642937
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 60
  | 9 => 67
  | 10 => 60
  | 11 => 53
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffced9e6f6ddedf7ffffff7df7e7fffffffdf3fbed554cd34d33fd5f299f4d3e99ffffff90410087fffffe4100800fffeefffffadffffdd7fffffdb999e1a69a7859933c169a2d3cbfffffffffffffffffffffffffaaa99a69a67fa9a523a987532d
  | 0, 1 => 0xffffffffffff02000200040001ffffff7df7e7fffffffdf3fbefffffffffffffbbf7fbfbf7f7dfffff9451458ffffffe5144a29fffffffffffff35ecf7f0efedb999e5b6db7c799b3c9edb3dbeffc223ffc0823ff8440fffe040787a27e07e82788f449f813f44
  | 0, 2 => 0xf0f44fc0fd04f15ecd7f0afedb555dd75d7743fbfffbfff7ffffc3d9bf0bf697c57b35fc2bfb680011041045080202221044229ffffffffffff02000200040001fffbbefbeebdff7f777beef75bfffffffffffc0901190832114f87b37e17ed2f8af66bf857f6d
  | 0, 3 => 0x41040c00000001060208aaa669a699fe04808c841908a6aab32cb2cc02a0d660b2c16607fffffffffff81202321064229aaaeebaebba1a875dc6eb8ddd2aaa669a699fe04808c841908a6aabbaebaee86a1d771bae3774aaa99a69a67fa364336926d23b
  | 0, 4 => 0xf5f77fd3fdfff35ecf7f0efedbfffffffffffff6ffbeff7dffb4ccc349249070cc986c24984827fff77ffffd6ffffeebfffffedffffffffffffaa75de6ebcddd2000000000001fbfffbfff7fffd5544514511795e288e451c88b7f8557ff8554fff0aa3fffc2a9
  | 0, 5 => 0xd75d74e00000035d76bac000000000000000000000000003c2640f409683a84ca03d40497ffe67ffff867fffcc9fffffc4fffffffffffff31e8b3f067e88aaa669a699fe04000400080003fff77df7dd78080008001000000000000000018930c84910904
  | 0, 6 => 0x2208208a100404442088453999e1a69a7859933c169a2d3c8000000000001562886450c88b7fffffffffff81000100020000fffff2082010ffffffc8201001555996596601fb7f737be6f75bffffca28a2c7ffffff28a2514ffffffffffffd53aef375e6ee9
  | 0, 7 => 0x558a219143222dfe111ffe0411ffd6637fff4658000000000001562886450c88b7ffeefbefbaf7fdfdddefbbdd6555334d34cff57ca67d34fa67eaaa228a288bcaf1447228e445aaab32cb2cc03f6fee6f7cdeeb7ffeefbefbaf01000100020000
  | 0, 8 => 0x55ca65d34ba67fffffffffffff54ebbcdd79bba4ccc34924907008000800100002aa88a28a22f01000100020000aaaeebaebba1a875dc6eb8ddd3555996596601506b305960b301554cd34d33fc08000800100007ffff90410087fffffecb19916
  | 0, 9 => 0xffffffffffffaa359a2cb4598001eaa001eaac003d570000f5595544514511795e288e451c88b7f8447ff81047ff0881fffc080cccf0d34d3c2ccd9e4f6d9edf6000000000000ab94cba6974cfffffffffffffea8d668b2d16602aa88a28a22f01000100020000
  | 0, 10 => 0x11000005200002280000025e1e89f81fa09e23d127e04fd13ffffc8208043ffffff658cc8b7f8447ff81047ff0aa3fffc2a9fffff2082010ffffffd963322dfe111ffe0411ffc2207fff0203fff77df7dd7aa8d668b2d166000000000000006509840788092
  | 0, 11 => 0xffffffffffff57ca67d34fa67e000000000000008088841108a7c3d13f03f413c47a24fc09fa20000000000007edfdcdef9bdd6000000000000a835982cb05981555dd75d7743506b305960b300000000000003f7fff7ffeffffff8447ff81047ff5baffffd3bf
  | 0, 12 => 0xf09903d025a02000200040000aaa669a699fe04000400080003fff77df7dd7aa8d668b2d16607fffffffffffd51acd165a2cc055511451445e02000200040001ffffffffffffffffffffffffffffffffffffffedff7dfefbff6fffff90410087fffffedb5db3f
  | 0, 13 => 0xaaaeebaebba1a875dc6eb8ddd3fffffffffffe04808c841908a7fffffcf3cf4bfffffff3c5e79000006fbeff7800000124a24c055511451445effbfbbbdf77bad555996596601506b305960b302aabbaebaee86a1d771bae3774aaa99a69a67f81202321064229
  | 0, 14 => 0xffffffffffff578a239147222dfffffffffffeaf94cfa69f4cfffffffffffffd5e288e451c88b000000000000541acc16582cc00002208208a155ca65d34ba67f555dd75d7742008088841108a400000000000000000000000002aa99a69a67fabe533e9a7d33f
  | 0, 15 => 0xaaa669a699feaf1447228e445bffffffffffffff8559fffe154ffffffffffffffdfdddefbbdd6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffcc19e030c061e0001dc00007000783bf8000038000000000007c0f000f001e003fffff80000007fffffe0000000fff00ffffc00fffe003ffffe01999e186187819833c06180c3c0003b8e38eefc0f077f38fe77780000000000f80000000000000
  | 0, 1 => 0xee38e3bbf00000000000001fffff8618781ffffffe180c3c0003b8e38eefc00077038e07747ffff80000007fffffe0000000fffffffffffff01e003f007e01999e186187819833c06180c3c3fc003ffc0003ff8000fffe000787807e07e00780f001f803f00
  | 0, 2 => 0xf0f00fc0fc00f01e003f007e00001dc71c77400783bf9c7f3bbfffc47fc7f103f0f880ff01f887ff88e38e2207e1f1018e03110ffffffffffff00000000000000001dc71c777e0783bf9c7f3bbffffffffffffc0000000000000787807e07e00780f001f803f00
  | 0, 3 => 0x3cf3c3f0000000f3f9e1e00000000003e00000000000003ffffffffff83f0fff0ffe1ffc7ffffffffffffe1f1018e031100000038e38000000000e381c0000000000003ff87c406380c440003b8e38ee8000077038e077400000000000f80000000000000
  | 0, 4 => 0xf0f00fc0fc1ff01e003f007e00001dc71c777e0003b81c703ba0ccc3cf3cf0fccf987f3cfe787800001c71c0001e000071fce00000ee38e3bbf0001dc0e381dd0000000000001ffffffffffffffffc471c7117ffff88fc71f88bff8007ff80007ff0001fffc000
  | 0, 5 => 0xfffffff0000003fffffffffe238e38881f87c406380c4403c3fc0fc0ffc3f87ff03fe07ffff88ffffe207fff101fffff10fffffffffffffc3e203fc07e2000000000003e00000000000003fffffffffffc000000000000000000000000019f30fe79fcf0f
  | 0, 6 => 0x1fffe38e38f81f87fc06380c7c3ffc471c71103fff88fc71f88bfffffffffffffe1f1018e03110fffffc71c440fffffff1c06221ffffffffffc00783bf9c7f3bbffffff1c71103ffffffc7018887fffffffffff8000ee071c0ee8
  | 0, 7 => 0x3c003c007800ffe001ffe0001fffc47ffffc45c000000000003fff88fc71f88bfffffffffffffffffffffffffffff11c71c45ffffe23f1c7e22e00000000003e078007800f001fffffffffff83fffffffffffff800771c71ddf80000000000000
  | 0, 8 => 0x3c003c007800ffffffffffffff87ff87ff0ffe0ccc3cf3cf0fc00000000000007ff88e38e22f80000000000000ffffffffffe0fc3ffc3ff87ff0001dc71c77400003b81c703ba3ffc471c7117c00000000000007ffff80000007fffffe003c007
  | 0, 9 => 0xee38e3bbf0001dc0e381dd001ffe001fffe003fff8000ffffffc471c7117c0f000f001e003ff8007ff80007fff101ffff110cccf0c30c3c0cc19e030c061e0000000000001fffc47e38fc45ffffffffffffff0fff0ffe1ffc7ff88e38e22ffe1f1018e03110
  | 0, 10 => 0xff00003ff0001ffc00001ffe1e01f81f801f87c407f80fc43fffff1c71103ffffffc71f88bff8007ff80007ff0001fffc000fffff0000000fffffff1c7e22fffe23fff8881fffc407fffc443fffffffffffc00077038e077400000000000007f0ffe07fc0ff
  | 0, 11 => 0xffffffffffff03c003c007800e00000000000000000000000003ffc47fc7f103f0f880ff01f880000000000007fffffffffffff000000000000fc3ffc3ff87ff0001dc71c77400003b81c703ba00000000000000f077f38fe777ff8007ff80007ff001ffffc007
  | 0, 12 => 0xf0ff03f03ff00000000000001ffe238e388bff87c406380c443fffffffffffff0fff0ffe1ffc7fffffffffff8000ee071c0ee800000000001f00000000000001fffffffffffe0783bf9c7f3bbfffffffffffffc07f70fce1ff47ffff80000007fffffe003c007
  | 0, 13 => 0xee38e3ba0fc3ffc3ff87ff0001dc71c777e00000000000003fffff1c71f03ffffffc7018f8000007ffffff8000001ffc3ff8fff11c71c45fffffffffffffffffffffffffc00003b81c703ba0003b80000e0000077000000707ff88e38e22f80000000000000
  | 0, 14 => 0xffffffffffff03c003c007800ffffffffffffffffc47e38fc45ffffffffffffffff88fc71f88b8000000000000000ee071c0ee8000000000000fffe23f1c7e22e001dc71c774000000000000000000000000003f0f880c70188800000000000fffff11f8e3f117
  | 0, 15 => 0x3e078007800f001fffffffffffffff8000fffe0007fffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 103 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 103 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 123 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 123 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 123 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 123 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 49
  | 7 => 710
  | 8 => 1366
  | 9 => 412
  | 10 => 30
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xd173debed11892c7c140851dad870252ab766022a5f3878f9ea92e309d1c700097c2ec9494442b2c86ab5d2a851e9efa7377852871abfc9f6f58a2ab6e6657d86e2d37f86cd999a86ca079c866e77c7063fa52835e56615d5a093f564959cdb448993325469960ab3ed97ce83b57eb5f39aee0bd37b59ab6378f2b733628dc86359ccd0a2dda6b252d0105372b0c76bd24e3c50d2484136720a7ba7920a039611e00ad3c1916f75c1513b10b1397ed89120b2f590f5892b60ee138f50abe5af80621c2cf
  | 7, 0 => 0xcb882d00ca002b90c8801330c30daf50c05c2540b3341bb0b1726bf0b0eca1a0b0133210af435d70af00c2d0a9b69ad0a6e173a0a6c740e0a3f4f120a13cd6d0994257f0960970a095d5d9b094b08cf08dbb1f508acc9b908a3ff01085206a0084d8331083b31a8082aeb54080d7a9a07c4f17b07aecb51079286a8078ff36b075e351b06fefdfd06e3e8f706bd677206afddf70654c87906291ee7061cefd005d2938f05788fff0575cb7005536aa305107e2004fc761704f060de0480600403fbec38033cef92032b651203190ff002e3320902aa12290296e84b025187d2022d096201f78271012966410112a38100b5d4e3007b5c6800191f410018a5a4
  | 7, 1 => 0x18a3f34a187f30ae1878b1ad17e310e317da6e1d17b5f43a171dd3fd16d95fca16bda6e0167bdf9a167affaa16737176166ac4da164ec02516083f8315cf14b115b2688c156bdc3c1556aff614f6d57814eadd8b14d491c314b44705149c24eb149170a0146bb44c145d7ece144b79f813e960a01388667e1308768712f610391254088a124c01e9123e839e122240f511fad5e511cc9a1e11a6a156115564f0114e6845114a558411249bc110d45aef10c9e86f105dd4cc104d212e1046fc32102792631025601a101eac890f41c54a0f3ad70b0f0ee0ba0ec637ac0e67e80e0e31eae00e2a50090e0d67560da5aa500d114a300cf9c7bd0ccbd26c0cbc8ad0
  | 7, 2 => 0x2a3cf7b429f45eff29480da128e7c89828d4c52628a5b79527d325bf279ef90527680e912763fe5f2715e62f26e60d4026a764562662ab522631db7925deaef625d0ee9824d543cb24d00d29249d7387249ce3f62481d95f24115f1d23f9d1d523c62f20239baf352399771a2314f7c522ac63942268b62a215d3271215b6620210f6a2a20dee88d20d982fb20d86efd20d02bd220827db61fe847c71f704c911f52d5e61f3f864a1f21c6ed1eeba57a1e5d195c1e4269f11e2c97bf1e163fa81d6ba3e11cf51ab41cae6a9b1bfba6501be79a841bb6e19c1acfad041a98aeb41a95033d1a7ea8bd19f909c0195521451936e1711904ea471902453f18c6294d
  | 7, 3 => 0x3619226f360d9ffe35c1d73c357f115f3572156b356efad73521c24734efb9a434e11dc5345d6f84344ad0ef33e8392333af20c63378e4e7335f727733260861331a0c8232bb31ca32a613dd3279fded326175473242ab3a322eb44b3210512e314ffcd03118b9dd30ed784130dfa4013034196c30089b232fc185092fb13eb52f93cdfb2f7b3c662f61e8202f34df532e9f11782e8664b52e28e2f82e10112f2dd621082dc94b302dc2dfc42d8e44142d5eee2d2d3248a42d26727f2d11aacb2ce6f1e92cc45b482c59084e2c4a4c9c2c23a4cd2becf9ce2bd5f3732bd2ed2b2b9c948d2b99cd4b2b94de7b2b4d2cc72b40b06b2b367fec2ab9ab7a2a4260a5
  | 7, 4 => 0x45e636104527f56a446b1f00442fb54e4417f27d438e393943202ddb4307692342bb1ce642a0504c428905764263204342315828421dfd1941ed537f41ad4203417fd75c417ee3954173f12440dff85440db74a640b97aaf407c85fe4015478e3f8754ab3f823f233f55e9a93f4c38f13f2839c23ebe37bc3e8517dc3e7bcf3c3e4a25413dbd83663d9dfddc3d40aef43d2ffe543d07eeaf3ce109b53cc019ee3c76fa543c00cbb73bf207ad3b9ad3573b71bd133af8932d3ac2caa03a5a293939c720ce399ed1a53961ab743919468e38f7a06138c9f987389f9979389842de388f06ec388961793876ca61385d865238529fc63833968b375c47453647c5fa
  | 7, 5 => 0x5ad29a4f5aac5bc25a990c2659ee7eca59a1546b592cad8358936cc058006455579aeefb57624de156d4c8cf56c84a7355f6192755ebd13d55a968fe55a73155551c23da547ddd8e5440407853e34123534bcb455298ac9352989d0c51ccdc3c51ad47235158f0fc50f3ff3150bb8b75506e1bf9506c765350331733502cb6245005de674e2db7b74e2822ce4df8c08d4d8ed1ea4d49ce1a4d2cdb454d1f17d64cefc05a4c90fe7c4c727c9b4c66347d4c25d51f4b9831b44b723c9d4b1fdc7a4ac600684a2415d24a2329324a11a03249fff21b49ce220248eba98648d23f6d48a6d81f4824ed28481e3e9847e8a10847b7c50b473ab027468e14ec460c6946
  | 7, 6 => 0x6defb2df6c7582446c6166556c46fe1d6bf320536bae83406b6a7fc96b06d8596af31f3b6a46085669d70fb969982383695fc0e76945a2976933956468c7354f68b1df9f687de418684ae3b968485eee681ef57067eb38d767611cdb674dcd3f67407b3766510e03662b2c4165e0637065ca9f9a64ba5b586494b5b06453dfb66413a0d063e9474d63e0daa3625f469161fb5dc861cbf30860cf0c4e609f99ef609c63ca60839a93600fb4da5fad34ab5f8f6a405f0e33db5e8de9c25e87ed725e40217b5e2534e95e058c885dce1dc05db0285f5cbd46a65cbb92025c68f0065c15c3835c015b205bc34d7a5bc1c96e5b8dd0ad5b7321425b2ddb995ae5db93
  | 7, 7 => 0x88276a9087ec1fa787cc0277877f23ed867d8416863d279e861c3bc7861a4cbf861270d2854ef5e98517c0a284edd7e7845f375b840804e483780e138324e1908323c835825534eb822a723b81c13bc381a82a33818ec21281455a8180e85d32808cb3148048b4bf7fcbf2717fb9bcc77ece01977e10afa57d7dd6847c7eb2c47c5e78707c0430ef7bf0e1537ba4b4997b625a5e7b3d72427aee3ab779e8205579e2279579d4d0b9798896267922befe78f263cb78c7d1f9789a34d077b3098577965804771bb92a761e7ac775f9ddf474d2a6147429fa147321c89272800b797185542670bc2378700126ab6f72dace6f00febb6e9b978a6e49712e6e1db0ed
  | 7, 8 => 0x9f7cf4f39f3892489f1729369dfb9f7f9de572829dcd1b1b9d9cb3929d7967ce9d6a155c9d09aa789b471c519a5305f199f209fd99d8ccf99999a7579902dade98f280bf98a364519899744c9803b71e97eabfd997e37cca97d5f96396cf592a9687521c9607078295e959cf95c8425495b65dfc94824a5f9422d9cb93df4d1a93b627ab939879759334e3e8931aa84492bf23ee92b945029252f5eb9240c04192128a7a91e830f791d5b7e491bb35cf9170f7c9917088fd90e7f2799097b31f9058e3418ff063ac8fd2d0c68f16ba4d8ea6ccec8d9ed34a8cc3feba8bdb01c48ba9c2788b82c2b08b5e6f088b21d30189a4733288db111588d183f98882d918
  | 7, 9 => 0xb7df36a2b69d0daeb627a81bb6231b1cb61ad8c4b5c32608b4e171bdb4bce919b46fbebab44c707bb4369edab3b02ff3b398956eb3615525b34f3218b2a05493b23fc7a6b23e3ec7b1cc755ab1caaa69b1a782d1b13661ebb0d67f1cb0541e95aff118d6af90adf2af05774eae852cb4ae27bc2bae1d5b48add5eb8dad408b50abb3091aaae0d7ceaaaa1b96a9f64f15a9f3d508a9ac2edba88e0afca7cf0820a7bc3d63a7b46245a707c70aa6d86ebea64789b6a5a9b448a54223eca4e76e44a4cfa142a472fbdda400e7e2a375426ea35be392a33c228ea22c13b6a1e18f58a1380a57a119fe9ea11191f4a09bacd8a025d6c49ffd05899fbd3fd99f8ffde2
  | 7, 10 => 0xf0920c76ef707ef7ef53cffeeecee401ebc455cbe9a9c4c8e52e2911e3dab9d6e0d2720de09fad44dfd5ab71df88f1e5de7def6add568e15dc47e087dc240c81db1629d3da53ead8d90a0134d877d3a2d83bb3d8d713fd33d60bbfeed4e7c6f3d46eae33d46a1c94d3b8096dd153911cd0658df2d0393611cf717792cf67f083cea1404ecd787ffecd01ee6bccb4c40ccbd8ab63c94605fbc81bdad2c743ec93c7034854c682fdbac5ffca38c5b198bfc3b0da20c3141c05c2dfd697c20ee586c1d5c5a6c15f5ef0c10c302ec0d4ca20c05cef07c0328777bf85ec3cbe55ac8bbc546675bbaadb1ebaf17c84ba9b00b4b948a79bb8d56beab875c336b83b650b
  | 7, 11 => 0xffddaafefaf2d2aaf9882daaf72cb833f3cdc4fff0c94cbf
  | 8, 0 => 0x6182c4a05ef768a05ddf6e105d7113d05ba4bef05af4b05056c70b3056a4217053879fc053350d305251eed05069cbd04f91e32045a5ab0044ae36a042fc39a03f6a3ba03e71a2803dd2bb003a0fc16039daa68038c12b303820e3f037bbedc0347b70103428b23030c788303050f310304e10f02dfebad02dc89a502a1dbde024db875023172f1022f5b9601f7827101e6f68c01e197f401d3d2fb01b381d3019459db018bf2b00177f73801717367015aa3b1014b17eb0128395a00fb7c6200c9dcec00c9d57c00b3358d00a59a77008eb634008cde57008b95ba007b5c680071fbf90061591c0046f3ef002c510100245f780010576f000f54d300026855
  | 8, 1 => 0xd74b06b0d70b5750d67e9e20d4abfac0d2ca8cd0d2bd1710d1dbed60d0d94930cff8fc50cfa44f70cecdc840cb70d590ca7f0250c657dc30c5205480bf95fd80bf2cb5a0bc5feae0ba477800ba118ac0b93b3bf0b7620ce0b5e804c0b44c3af0b25606c0af435d70ab182b30a9406040a8718100a6ba5da0a63fd8c0a4eb8630a4450ea0a39349c0a2567f90a21f2240a19d1db09c3cfdf097a0f92095d5d9b09380fd408f0385308ebaecd08e3496908dbb1f508cfdb9108cf885a08bcbd2f08b7e027087d8411083b2c9608084ff208079fc207b09654078b702b077240d4074f616d0728bedf06f173f906e53df406db22b9069fcbed064dff6c061f7791
  | 8, 2 => 0x149c24eb149c0fbe14354051142918da141ce8fe13e6c69513dea6de13d8445e13c082ef13827fdc13753dcd13680d6e133becf31337a61c1313e1d112fc728a12d22cca128dde3f12221bb9121ac0c511f56dd811e8d27f11d7a64511d65cdf11c3dfe511ab792a1198298e118fc0f2118dadd31134d98b1105a0a210b0efe1109ca0101046363110442ec5102dca86101b21d010182dcf101235fd100a4e400fe8599b0fd5e9930fc9baa40fc534b10f41c54a0f3fa5900f3bcac20f0ee0ba0ed7f6af0eca28d70eab56a80ea51d1e0e9c47d60e8866b00e57e5130e4385130e1846320df195df0de3c5190da56f990da26cfa0d93f6b30d7c87c70d75b552
  | 8, 3 => 0x1b929bc91b87837d1b71c1d61b676a4e1b53b91e1b433bd01b421d101b1cc1b31b0732201b02b2151afe9a501ae68ee11ac230101abddd331abaffc81a93201d1a904df31a8f536c1a83ce1a1a572e131a56a7a11a49e2881a49b3f11a39c4c91a08d17619fdbe0c19bcac0d19abb9c3198e6a0a196ce1b1195c3b8119471f3b191e22c918c6294d18adeb1218673aa517e9d02a179a2e9017637dfc16d0c550169d2a4e16880dc5167d201316775d8a16737176164f7e60162a8be21624964c1613162d160d6be21603b98715e7752615d49d3915bf8f6b15bbcae3159066cf156f1c9a15638d1f1560919c15604bcf15129ba8150ceb1814dad61014bec49b
  | 8, 4 => 0x2461f7992459b98f2454dfeb243d406f2431c40d240ca3b72400627c23e0f56c23d8a32b23a3859e238ca41c2355818023461b85230abeff22d3458222cd457822a71c52229d254b227452d5225eb2ef225554e0224ee17e22224e8c220213a721df259321c729e42179688620f1e79120b74a332078fb881fd768871fc0ffa01f8f8d0d1f22d47b1f0b598c1ee80eb81ed5f4a01ec8eb421ead58721ea836ee1e9de8ad1e655a571e3004351df4b2581db176051d99665d1d923ce61d70ff761d6640371d5d50931d52f09b1d38862d1d2cf3d91cca14431cbdc7791c7f27931c74c8ec1c5eb65b1c4786011c2afabf1c264f461bf000191ba297a01b9f8284
  | 8, 5 => 0x2c24d2f32bf840092bf33b1c2becf9ce2bd2e7342bb5cb4e2ba526432b9a38532b9894192b5545fe2b4d2cc72b4a390b2b1d04af2afb6da12afa62812aee3e1f2ab4885c2aa8f53c2aa7af532a95a5a02a712aca2a69856a2a48c0ab2a4383fa2a30658a2a1d15ee2a03035429ee9af7299e9753298988ad294bacf129324e1528f9b4c528dd795228c98fe328b1ad27289f23d22857c2bb27c4f88927c17d2c27b98fbe27680e912765642e2763fe5f27553f2c274f81aa27297bda2723133826f0692126db30f226d2f08826b01c542669b49e2646a2a92631db79262650f625f885c225ae396d25a19b0c256e74e62533925724dc59f324c77ab924641db4
  | 8, 6 => 0x35552827352fe0c434fb564f34f6c0e434f2007c34f1c5a634c8f9ad34b18b0734a95206347299f234341de733b92215330ea421330ca83132ed48bf32e628cb32d5534532c802b5323109f431fc8dd131c1ab9931a5d19d317111c3312f3a68310a9d133108a64b3078c95a30398f3e301f00e1301d9b4b3008f9a52ffaccda2fe917da2fb57db12f9952382f6f4dae2f5117bd2f3ba28f2f1646cc2f00e2922efdfad82efa42272efa23982e91da572e7ed7252e5c05872e3c2a6a2dfab8e92df8c5502de599d12dd621082dc4ee1f2d8ef62b2d55285d2d35ae4d2d274a572d17516d2cde318d2cd932ef2cb8ac4c2c76f7452c6589802c5df2d32c59084e
  | 8, 7 => 0x4187e60c416ae6a340f3794040dff85440c7e707408d5768408afe59404376154017cbab3fb11c053f938bc83f234bcd3f2081f13efdfabf3ef803273ef323d13eea2bed3ecb1fdf3e9051693dda593a3dac13b93d3ac5e83d1805f23c67770a3c4be6cd3c4397973bf207ad3bcb07e53bb3a70a3bb0f54b3b9f607c3b5419453a9fca933a93539c3a812f533a2e2c183a2d3b4839f8498239d978103978cc51392f0d983900ffc838f720ba38b02407380feec537f5786037cdc8fb3793281d376d5ad8376c2a16371507303700099536f6c63036e651af36d8f68d36a9fed33693a73136650291360fe99035da489735ceb84b35cd1eff357d985f356924e2
  | 8, 8 => 0x4a4791e74a466fab4a1a2b9749edfa9749e8c89049866d27497dc9aa48f1f97348eba98648e89a4648e1b98148c46b1048a025e94896ed0a4896ce4a488efcd0485e3749484101e4482e3f47481e3e9848042bfe4801128d47f16f9647acdf5f479d1394479c5d2b47727273474cbbd7474608e54707442046e2518646bf18f0465f8381462aea09460539f4458825a6455c56bf44fa1db344f1f74244bd14a444b38c5c44a2f8254477653e446b1f00446036eb445f43e9445e25fc440d3fa043c6c9b843bab977437cc8f843750b25435f3fa642d4860442b9b97142b62230429b3b2042701b5442632043424071c84229d583421dfd194211d02241a6ff0c
  | 8, 9 => 0x54757e095460c2dd54492d17540ebe9453d3559b53c7a579537a7cba5338ca99531d96cc5311d3cd52eafc7952c11e20525a1b155256f7ce521a8f42520def995194edea50ea69ea50e9642050a5f51e50a4d41050a208b3509fcdc25095ad6e507adb28506e1bf9503ce67f50382cb04fe0a1b14fbf250f4fbccc004faed83e4ee5746f4edb1dae4ed224d34eca9b114e7811204e520b5f4e37f8c54e2db7b74e21b8d74ded0cc74dac8deb4d9a6b564d74e6164d5e2f374d2ad5f74cb52f924cb43ec24c60b7064bfae0284be6c27b4be4efe14bccc1914bb40c424baa8edb4b8057ab4b3727814b05e6c74af3417b4aa702034aa16cc64a9b4b264a85e6ec
  | 8, 10 => 0x5c941a655c8812845c87c3b95c538bcc5c18c6095bce9ffe5bc1c96e5b81b7ff5b60bb865b38f1b15b1890225afd42295ae64b995aca1dae5a9b151b5a885e255a3793c35a33e2d95a0634c059f0bc1459e8409059e58f7a59c793d059977ff8598f6dac598e73f0598e479a598ddfb05973518c5969550059006c8158cf642858ccf22258b83ace58ab15bd588fdd5c5873a750586d0ae7586cdc5d58100dd757c89bf157c4b4dd57b5bc5157817800577cac465768511f57500c3f5743d83d5735f9a5572208d4570c6f6457071c3856f9cbd956d72ed2569cf8bf5689eba35650cbc35641bcf1562564d955e5d87155b6daba558e6c9d555224f454c77542
  | 8, 11 => 0x66d030916683faef66448b1d662b2c41662ab31d660b6b3d65f158a365a49a46658c5804650b718164e99e4864cfb05664c0419a64ba5b586494b5b063e9474d63e0daa363ae624263852d80636b17f9635a9c0b6343e9946334a95e632bd78a6298e33a629836d1624628896235c30e61f7930961d38b7561bb444561ab4a4261a9c5a861622128611cc672610ed76360f67ee960e1a9d8609f99ef609c63ca609196a8608016ca607f220d60545adb60395e0b6032891a602d2cf65fd8f3275ef7605b5ece25885e5cd7e95e4e3e255e24253d5e1621505e0501665ddd01705dd01ec85db0285f5d8cea415d0cea665d08d5915d0553ec5ca815a85ca4974f
  | 8, 12 => 0x713ae514710cc4ed70ec942370a9a25c70a5343c70a30788708c04e07078e608707364f5706e9ce77069e7a87040f63a6ff5963e6fe6876c6fdcb9b96fce31716efe547a6ecef0f56e94ff426e43f4c36e0c35176d9f939c6d2505ed6ce6e3a86ce635026ce1f6066cd34d7d6c81cf0e6c20fa646bfbc2496bfa55066bf320536bd004d06bb218d26b950cb76b6a69046b62e7bd6b3f3e486af40e616af397156ac94eb06a9c940f6a88ec956a85dfae6a4f9f6b69d94b6f69d70fb969d3ef2069bd8ff269bcfd1f699640d169856c2c69319245691db11f69039e8568be2e5c689287d6680bba6067dbd3a567c1f33c6793ca68677399cc67509cc5670016eb
  | 8, 13 => 0x7c0c6fa67c051b247bf0e1537be009e77baffad47b9b2ed57b51f31e7b1b95cb7b198b507b06eba37add67d17a92bdda7a5df75c7a24d77c79e8d61479871a65796481257942a2e1793a1a5b7920372578ea1801780d16de77f6067777f2f7a577913b18778e24de778c31c877714a89771bb92a770da14c7689584476763bb6765b26a2762f379e762e0c0d761205aa75f9ddf475e19f8575c3831a75bbacd87588f5567546e97a7540a6167531b14b74ab520d7476cb807472a35a745f53be7451f67c73f20f4173cdc43773cab93173534d9e733bdd8273331215730e1f7b73071a4472b98c94728fc524724fe038720c992271aa6933714b1754713e067c
  | 8, 14 => 0x8694873c868f9e32867912bb860d45b585ecb3d685c9004a85c2e0fc85bfb421859f1f8184d6e3b284bc655284637ef2840d727e83c1e88e83b6c383839ba84f8346f79683402a7883149a4482fd649982c96bad82ad6e3f829de3968291441882851b45825534eb824beb8c8249479882047dff81e443ad81d2b06381afb777819f2463819bd65181969fed818b814781889ce5815cce5f8040186e802abf1d80084c277feff27a7fb9bcc77fa06a8e7f9b141e7f767c747f6de7227eaf4f5a7e9c3b4b7e82c5c37e2b17607e244b5a7df89e587dda6e267da222887d7ca8ea7d742d667d592f2a7d1637df7cd51d1b7ca1cacc7c7821617c28ba787c1120b7
  | 8, 15 => 0x93f71cee93a518a593a009409340242b9334d6a1931eddf093153cc49300e61592a2fcae92607c68924f72549240c041922b5c0792276e0891d5d92e919b42cd90f85cca90bdf752908ba107901d98948ff1716e8fd1371a8fca70fd8f3ea6ea8ed83cbc8eaade9c8e8c1e9e8e6f6fac8e58f7a88e1a1b718de6b35d8dd2c0048d9ed34a8cd01bae8bfdea628ba73a9f8b705d408b5e6f088b22fca68b0445048a86ad638a79fb1f8a15fa048a15285889fbecbd89bd2cc98994a4c6895246698948e85a89105bbe8901cf9588e80cda88db462c88d4357f88d174d98898ee5b8873bb70886be802886814fe8823f8cc87f5815287ec1fa78779aebe871a1111
  | 8, 16 => 0xa21b2626a1e20646a1cea4bda1924a0fa14f9a0ba148ad1aa11191f4a0bcdd19a05dafe99f81f6ab9f6e110c9f48d6cb9f2ea13a9ef5815a9edb6ec09e8923c69e5003e69e4d7dc39e0d10fa9de832519de572829dd0efe69d5de4479d3ff50e9d30bf249c0820cd9bd5d3a59bc51cc89b777ade9b71dc349b471c519afed0ac9afb80ce9af762f19af2eb7c9a398ce299c7240d99a524539916ec469894492f989107df984105c697f3f6d897ef80ab9754d044972747009710a6f596ffe1ce96f0327496ea826c9687521c966d3f82963123d295c8425495c72df295c700ce9574fc859563466095201e9894d04b12949d26b3945ed133941bcdd8940a6c8a
  | 8, 17 => 0xb277a0cbb23fc7a6b1f84598b1d437e5b1a6414fb13b2561b1102740b0d70760b09c46beb051665db04da90db023b70cb009a472afe9685cafc87cc6af9e94c6af4b8159af05774eaf000928aeeb307eaecaf463ae75158dadfe7e58adf2f5f6adc6fd91ad85d426ad5add88ace056b2acb0e69cac2c27cdabe58abcabd02682abc4a705abb0a81eaba29ceeab623f55ab3cec68aae1f4bbaac80940aaa0bd87aa9e0664aa246c4da9def391a9a987fda9a876dfa970681da961594ba86eedaba8605945a83f20ada8386962a8249728a7fd71c0a7fa0601a5a50ee5a59afe5ea5530a9ca4cdecb4a41ec59aa3bf0337a35991b9a26b7de3a23db8d6a2325e03
  | 8, 18 => 0xbea47160be5729fcbe55ac8bbe29065abe137c31bdf9f47ebdefe67abd68f835bd626bf2bd6127a2bd53a917bd1a243bbc8f4f7ebc3882b2bc308b77bbf76b97bbe006abbb97845cbb76f447bb745431bb3e108cbb3c6101baf17c84bab08335ba602b78ba46ef30ba33da07ba2bf6dab9d2821db995bea1b912db87b89e8917b89a4bd5b885e437b880393bb8656937b82c125fb8186814b800bae9b7da0e16b7c6fbfdb7c21622b79dc971b773a68cb7555a5fb7435355b6f4cab1b6ce2918b69d0daeb644e729b5cce227b5b4b5e8b5aef606b57b9608b51da894b4c4bc50b454cc3ab4194d89b39dce77b398956eb364ae97b35feeefb329551eb308f1bf
  | 8, 19 => 0xd292fa8ed25dfc7ed250d5e9d20f6f19d1187107d0e38e69d076e9f4cfc2850ecf214df7cf1a7f1dcebf862cce279ad2cdfb57abcdf9bb3acdbb1796cd75390ecd63eae6cd3d5fe9cd10e9f5cd087d4bccc5ba0ecc08f40dcbf8a2e1cbe2d3c9cba026fdcb8716f1cb46df85cb214f4fcb073cb5caada87dca7bd1dbca49199cc9939ee9c9552c92c8a1dc3ec853e5a1c81bdad2c7fb9dcfc76277c6c6f5bc03c69e6f1fc655b117c607d4a0c4fea445c4473fe7c42f0bcac428a9eac42762a2c3aa903fc39ac4cfc38699e1c32b360ac2de5932c23db30dc21f0714c1ee8d4fc1e5e734c1c961a3c12a133fc0d80ef6c05ac253c021a273bf7ca2ddbeb31667
  | 8, 20 => 0xeccf4c17ecb6283cebeeea6cebb8ad8aea6ca943e937bf2ae80e8238e7c35251e7aba2a2e755239ee64edc15e5853fbee5766501e45310efe442ddbce300b4c8e2794f29e211c41be18d93f9e15e37fae1068b0ae0db149fe0c98fece0c10e8fe081fe45dffc3c88dfd5535fdf995cf2df4e7042deff5c0edee37471ddec0a62ddbc968add7e8c62dd4f5abadcd81a25dc798e1cdb083645db01a737dadab771da853ce9da82a149da6b2a4fda640c66d9ec5e55d97a934ad89fc7a5d86fb895d66e0bacd60d9d5bd5e9e041d59c3612d5877ebed53c4ed7d4d8c5f1d47590c9d45cf682d3f51979d3b116b9d35f1270d353631ad33abbccd2f7b81fd2a5b3d6
  | 8, 21 => 0xffd7375eff3d2bb6fe82af2efc50f335faf2d2aafa846068fa6270ccf993b955f9794782f9095eeff8ef888cf80c4338f7726fd2f72cb833f7273febf5fd93b4f425891bf3a784dbf1c5bb52f0dd42dcf0437a29ef602a22
  | 9, 0 => 0x18c9b76417200d3a171875c6170559b116d17ef215ecdf7b15b7fcdd1526407d1480c3091464369913ab5aa213741cbf133f3a2112cf045f12afea60128e6dbe128c14af127e08431277236c120a6cec11ccda2b11aa665d0fd78a7a0f06994d0e703a800e65393f0e4252850dd52f760d552f9b0cb7f9e60c773f860c425ce80a7c280e0a6194db0a39e97509d68ccf09b19a3508f35af208ef3945085b85c80833f08108013f8707c4f17b072f7f9a0711a0aa06d230d806c2fbc306b05b56069910f8068a0226067efe5e0576d511050fba7704b65988044a390703c2c1ef034b3afc029f3d030262d47701db85a7019a688e00ddf2a300d5075b0028e6e6
  | 9, 1 => 0x33ac83ab32a51194329d7a203261d37b321af59831ce1ffe31aa4f802fb62c572fb13eb52f7ff2802ee480802ecb0af82e96285a2e8161812ddbe40d2dc2dfc42dbc729b2c54b4db2c1fd23d2b61d0852b4e1fdd2adb030f2a63131729cf5f9a28c96274279ef9052768b4922763fe5f2656a6052629e4ba2603f20d25f5452f25050bbd245f8e49240101dd234f5f79233b13fa2337f35b2301d1c921eb7d3520e76f1520d44a1520caa210209f67771fa127401f1ecd9e1f17362a1de7d8d11d8ec8941d4ba48b1d2ad1231cca14431c429a3b1bfa5e071b87837d1b7a5e6c1b427a201b3c53961ad4e0f81a97e4a01a1f54ee1a05425419e9d5f81935d7e5
  | 9, 2 => 0x55e31dcd5509264154faa4b65455274253064a7251b2884750db4ec850a5f51e4fb656414f76e66f4f3dc68f4f23b3f54f1cdfd54e2db7b74d7bc6a14be66abd4b68370a4b3b30b14ac2b9964982a83a495d0464493fdda948dc8e64489a603547f1495e47aa86504732c7a147007dc246ae7979460f732745e81771455463f44518904744a1f91243ff70dd43fc7b9e43d55963428905764273a13c426fb33d416b83fa40c60686404bf1993ed463d33e74f39a3bef7fd43ac240543a74c38c3a5d6d8d39dce9fb3958a0f338fc484438e1339037b4ecbb36c157f036b8da2f360b263135c8138a351f28e734ea464934ac1e7b3420a59d340a2dc333eafd3e
  | 9, 3 => 0x799d71c7789c2ad6759d1f7e7546e97a7530fefd748f851c73f509d673f2d574707317f8702113af700834af6ffad12e6efb5b9c6e9f6f316e6a8c936db13d6a6da7df5b6cb8407e6c78d0ac6c3fb0cc6c259e326bdfc9916b54d7926a629c2a69982383691b86d6687457946822534b67bbebc1658d4dec650d018564e7d07864d81ee76486d2e8646192be64092e5d63e43bc363e0daa3639c5e32632cf89862877b24623d59bb61fde9e961c4ca0961aab76f6197dc4761586c75611f4c95610539fb6065e91a5f758b795e46c38d5e11e0ef5dce195b5d3c4ef45ce76ccd5c746d025b5de9415b104e755adb6bd75a3189ca59bbd976598c0c56586cdc5d
  | 9, 4 => 0x9953237f993d545b9856c76d980b978697d6b4e896a4d8cf95beaa3694f4e1e2942acd9e93e7b9b693b2d71892e93b1e92e0a5cc923b285890f4bfb19087ed36904481bd8ed83cbc8e32bf488e1197198cf9d90f8c545b9b8bfd45d98acae67e8a4aabf08a31c07588e1b3ce869920c38679d8ee8655e29085d45b7a84d0837784bdd5fe83f95bee83eba4b283a757a582912c5382275db881825f168137bedb80f84f0980dce1a280bf2f2980a51c8f8059a2527f3218677f07cb617efd35c97e66cd0b7e439ce07dc14f977cacc4a47c9ce0757c5139427be224367bad41987b6dd1c67b6994847b4f81ea7b34b1e67b1a9f4c7a915ed17a72d5957a42ef3b
  | 9, 5 => 0xd2ef6187d05c516fce1a08b8cd80cb62cd75390ecd087d4bcb9ed109cb4cccc0cb0a7545cb016cf9caf95395cacc134fcaa74f4cc7e3def8c6c9e3c3c5abd254c576efb6c4fea445c003a5cbbf203be4bccd30b3bb3c7b0cb9fa876cb917cd8fb8c5c946b784314fb681ee9cb54ee1f2b5416367b4c19312b23fc7a6b1fbc708b1db0aecb1c03c6daf8570ebadd2a1dcac857047ac508da9ac0707d9ab618a65aaaa1b96a9e30e3aa9cd6521a854886da8482499a80ac0dea5743e0ea54897d8a4050625a390573ea07cc436a066b876a01ea3699fe9c0cb9f0fb9b49ea399339dac62129d88b8ae9d61322b9d5b8c8f9cbba7049af246f3998d22fa9980045f
  | 9, 6 => 0xfef6a1a8fe803dfafcfc83f7fa6270ccf9c879c4f96c2465f50052a3f2721ab8f0ca0198ea993629ea77234be9764001e5439b84e50eb8e6e1777f9ddffc3c88df995cf2df56bf14de8ea551de6e8c22dd2676c2dd0c6428dbed6b78db368354d6f86189d619b7ccd5c7b383d4255eac
  | 10, 0 => 0xf4ea3e47c56e85b2c2f82f95aa179779904481bd7be7163e7b9511f563e0daa35c4f4d0e4328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b2eaf12402a92cbe42a8b347019d9378515d5932113753dcd12859ef012462f1e120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x8704106840402870410684040300000564402041049946440400104d926440401374591001440110499464404018704106840401000414644030237459100144003745910014403475d5264404027841a100414021049946440401870410684040227459100144001049936440403375d526440400000002644020400041264403038704106840400000d91044030237459100144001049946440400104993644040247459100144037841a1004140287041068404024745910014400274591001440200041264403028704106840400
  | 6, 1 => 0x11d10055300000d96544030210499464404004745910014403374591001440287041068404017841a100414018704106840401375d526440400475d5264404037841a1004140087041068404000005910014303274591001440327459100144017841a100414027841a10041403
  | 7, 0 => 0x11d06855302001d5008063010011d1001430000041264403000018100855300000001000620400099068403010000210416303001d4018023000009d10041302001d53644030100041050023020001646440302000d946440300001d5100063010005536440302000dd0685530200000154402010009d1000230000000104062040009d100413020009d100413030001601802300001d516002303001d51040630100000064062040001406840302000000000000400006364403000019d0500230000006650413000005510041303
  | 7, 1 => 0x2600163020001a100413010001e654023010004126440302001d4018023010000660016302000551004130000099654403000005d650413010005d650063000004136440300000005644020400016018023000005910014300000066045530100099364403000001e36440303001d5100023020005d65006301000dd10014302001d9100143000001c06855300000556540230100016018023030005c054553010000010440201000551004130300041464403020000000000004001941040630000041068403010004010414301
  | 7, 2 => 0x19546440302000dd0684130000016018023020005d654023030005d050023000001a1004130200041068553020009d06841300001d5068413010005510041301001d5104063000001a36440300000d96544030300041264403020001e65440300000d946440301000591001430300002104163000001e264403010005d650063020005546440300001d9100143010001e364403000001c068553030005c054553020001626440300001d5100063020009d06841301001d5100023000001e654403020009d100023020004010414302
  | 7, 3 => 0x6104163030011d068413010019d00855301001816005530000006104143020005d050023030019c104163000011d100553010009d100143030000056440204001d50684130200000000000040011d068413000011d264403020001e654403030001a100413000009d100063000001e46440302000dd600163000018160055303000160684030000195018023030011d06855301000000000000200099364403020004165440302000163644030100195364403000005d65402303000554644030200000100412040005910014302
  | 7, 4 => 0x1d500806302001d500806301001801045530100055104023020001601802300000553644030000000264402040009d068413010009d100063020000660016302000dd2644030000055464403010005d65402302001d5160023020005d654023010018160055301000401041630200016018023000005506840302001d915402303001d5100063020000010440204001d516002300000dd0685530200041364403030019546440301000994644030000041364403020000660455300000dd2644030000000464402040001d16002302
  | 7, 5 => 0x5d05006303001941040630200099654403000000010041204000dd60016302000591001430000180008553000000000000003001d91001430200000000000040001e264403020001c068553000000010041204001d4018023020019d05002300000410684030000099068403000000206855301000553644030200041264403000009d068413020005d0500630000000068552010001c06855303000000685520300195364403020009946440302000551004130100006104163000018000855300001d5160023030009d10041301
  | 7, 6 => 0x11d10041302000d9654403010005d050023020011d1001430200040104143000001e654403000004106840302000591001430100000000061040005d65402303000000000000400180008553030005d6001630000000000021040018010455301000003644020400000464062040011d6001630200000000000040001e6005530100000068552010019d05002303000dd1005530100041068403020019501802302000410684030300040650413000005d06006302000993644030000002068403010001e154023020011d06841303
  | 7, 7 => 0x1d4018023000019c05455301000dd068413010009d100553000001e600553000009d1001430100040654413020000660055300000993644030200000018022040011d06841300000dd100553010001a10041300000dd0684130000041018553020009d100413010005d60016303000416005530100195104023020000046440200001d5264403020009d100553030001e600553020005d6504130000040650413030000000000003000020500630200000364402040005d050023000001a6544030000000100412010000006855203
  | 7, 8 => 0x1e1641430300006068403010005d654023030019c0181630200000564062040000000806204000dd6001630200000364402040009d06841303001d9154023010019c05455302001d526440302001d4104023020018160055302001d4104023020000660055300001d516002300000dd10002302000dd068553000001e1004130300016264403020004146440300001801045530200000654402020001e1641430000041654403020019d01802300001d5068413000009d10041302000000000610400006068553010004010416300
  | 7, 9 => 0x264402040019c104163020019d05002300001950180230100041068403000011d364403010000260055303001d4018023020005d05006300001d40684030000000000000010019c0181630000000000401040000000002104000001004120400000100412020004136440301001d500855303000dd068553000019c01816302000dd100413020005d60016300000dd1001430200006600553030000026440204001d516002303000dd068553020000006855201001d401802300000414644030200041464403030005501802301
  | 7, 10 => 0x413644030200000000000040004010416300001d4104063020009d10041303001d4104063020001406840303001800545530200000000021040005d0500630100055018023020009d1001430200006364403020005d60016300000004644020000000000000040005d6001630200055100413000009965440300000413644030000181600553020004065041300000000000210400000068552030011d1000230200055018023000019c0181630300180104553000001e16414300001800545530100055018023010018000855300
  | 7, 11 => 0x464062040009d100413010018010416301000dd10002302000591600230200000000000030000660055300001d516002300000dd06855300000160684030100000564062040001e164143000001e164143020000036440202001d91540230100006600553030001e2644030000000100412000005d6540230200040104163030001a464403010011d100143030005d0500630000002068403020001e46440300000dd068413000009d100553010009d0684130000000000000040011936440302001d5008063000009d10041303
  | 7, 12 => 0xdd068553020005d6500630000000000000000000000000004000000004010400040650413010001e2644030100000000000030019c018163000011d06855302001d510041302000dd0685530000002650413020009d10041300001d516002303000dd264403000019501802302000dd1001430000000364402040011d06855301000000685520300180104553020001c0685530000041654023010004106840301000dd0685530200000564402040000000006104001d915402302001d51600230200006464403020000046406204
  | 7, 13 => 0xdd068553020000636440302000401041630000041050023010019c054553000004065441303001d406406302000000180220400041264403030001e464403000005d65006303000000000000000000000000030019c1041630200000100412020005c05455303000550684030300006104023020004136440300000d90684030100002050063020009d100553020009d1000230300002600163030001806406302000002644020400000060062040011d0685530100016364403020005d0545530200000000021040000606840302
  | 7, 14 => 0xdd1001430000000100062000000000000004001d500806303000005644020400000464062040019d018023010009d100063030001a3644030200006600163030001e36440301001d5100023020005d65402303000dd0685530000041068553010009d100413030009d100143000000000806204001d5008553030019d05002300000164644030200000000000040009d100143000001a65440301001816005530300119364403020001e46440303000dd0685530000041654403030009d06841300001d5160023030005546440303
  | 7, 15 => 0x104402020019d0500230300055104023010004165440300001c016414301001d5068413020001e6001630300016364403020009d100023010001e15402303001d406840301000000004110400040104163010001e100413000004165402300000410684030000194100413000005d650063000011d06841302000005644020400180104163000001a100413020005c0545530000195364403020018160055303000414644030100002600163000001d1600230100006104143010001e1540230200000464062040004010414302
  | 7, 16 => 0x5510041300000dd0685530000180104553030000000006104001d401802302001810685530200006600163000005d06006301000dd0685530200000000061040000001802204000dd60016300001d9154023020005d6540230000194104063010019c018163020011d100413000019546440302001d50684130200000100412040009d1005530000000160022040001e600553030000010041204001d5100063020000205006303000000180220400000000000000004126440301000406504130000000464062040000000000004
  | 7, 17 => 0x4165440301000dd0684130200000000000040011d0685530000000000061040001e15402300001d40180230300016264403020005d050023000009d100023020005d0545530300041018553010019c0181630000181008553020019510402301000dd06855300000000080620400000018022040009d100063010005510041302000000000000100055364403000019c0181630300041654403020019c05455303001d4104023030011d06855300001d910014302001d4064063000001e26440300001d5008063000011d06855301
  | 7, 18 => 0x180104553000018010455302001d4104063000000010440202000dd100553030001e46440300001d4104063030011d10041301001d51600230200180054553030005501802303000001004120400059100143010001e464403020001e6005530000000068412030018160055302000993644030300002050063000011d1000230200000008062040011d100023030000056440204000dd10055303001953644030200000018022040001565402300000412644030200000064062040019d008553010019c104163030000016402204
  | 7, 19 => 0x1e4644030000000000000040011d60016301001d915402303001d4018023000000646440303001d526440301000dd100023020005916002302000000080620400059160023030004010414302000191040630000000000000040005565402303000dd068413020000000000004000162644030100016464403000005d654023010005d050023010011d0685530300000100552030019c018163000005d050063000009d100063020019c05455300001d410402300000994644030100000100412040005d05002301001d526440301
  | 7, 20 => 0x1d9154023000019501802300000dd100023000005916002300001d5264403020018106855303001d4064063000000636440302001d5100413010000265041301001d4064063030000000806204001801045530100016364403000000006841200000180640630200018064063030000000000000001d410406300001d5100413000005d05006301001800545530000055018023000019c054553020009d100413000000000006104001950180230000000000401040011d06855303001950180230300041264403030019c10416300
  | 7, 21 => 0x104022040000001802204000001004120400000064062040011d600163000019c0181630000002600163000009d10041300001d506841303001941040630100000000061040000636440300001d406406300000000080620400000160022040001a1004130300000008062040001806406300000066504130100181008553030001e1641430100040104143030004065041302000413644030200000000000040001e16414301001d510002303001950180230000181008553030019c1041630100006104023010001646440303
  | 7, 22 => 0x1004120400000000000040000000040104000000000610400000100022040001601802300
  | 8, 0 => 0x18552010000060055203000000180220400000000061040000016415203000000185520300000068552030000005006201000006540220100000000061040000001802203000000181620200000064062000000001855201000006540220300000104022000000001816202000006005520000000654022000000010055201000004644020000000104022030000065041203000006540220000000018162000000065440203000000000210400000264402000000010016202000003644020000000654402010000046440203
  | 8, 1 => 0x104162010000060055203000000185520000000654402020000016414202000000004010400000064062020000006855200000000004010400000064062030000000002104000000540620300000008062030000001855200000006544020100000100412020000010041203000000685520200000104022000000065402200000003644020400000050022030000065440201000006540220300000068412020000001816201000001004120200000008162000000010041200000006045520000000008162000000065006202
  | 8, 2 => 0x100412020000001802200000006504120300000054062000000065406201000006001620000000104062030000001855201000001004120100000008552000000065441201000006005520200000600552000000010014200000000180220300000650062020000010055201000000080620100000154022030000010002202000000500620300000060062000000005002203000006540220000000064062000000010041200000004644020000000018162010000065006202000000181620000000164142010000005406202
  | 8, 3 => 0x50062010000000000003000006544020200000600552000000005006202000002644020000000068402010000026440203000006005520000000600162030000001816200000001004120200000654412010000026440200000006540220300000068552020000000002104000001045520100000050022000000016414202000006540220000000464402020000006855202000001041620200000068552030000001855200000001540220100000650412000000036440204000006540220000000654402000000010055200
  | 8, 4 => 0x61040000001855202000001640220000000164142020000060055202000006001620100000364402010000026440201000000640620000000164142000000046440201000000500620300000018552020000000000004000001004120200000600552010000000006104000006540220300000008552030000001816202000001005520200000654022020000065402201000001045520100000604552020000026440200000000600620100000654022010000010455201000000004110400000068552000000065041200
  | 8, 5 => 0x20000000855200000000000000000000000021040000015402202000000640620300000068552030000010455201000006001620000000104062000000000000004000006540220100000100412020000006855203000001040620300000000401000000001802200000006005520200000160022020000060455200000006540620000000104552000000005002201000003644020000000104552010000026440201000006001620100000000401040000016402204000000000000400000008552030000001802203
  | 8, 6 => 0x21040000010402202000006005520000000050022020000010455201000001004120400000654402000000000041104000006544020000000008162020000065440203000001640220100000000000040000010041201000006045520200000160022000000005006203000000000610400000164142000000000000004000006540620200000000061040000010041202000006540220000000104552000000001816200000001001620300000008162020000060055202000002644020000000068552030000000040104
  | 8, 7 => 0x600552020000000000004000000500220000000000061040000000815201000006005520300000654402020000000816203000000640620300000100412010000000006104000001004120300000018552030000065402200000000185520100000654022000000000855202000001000620200000000061040000000855203000004644020000000654402010000005002200000000181620200000654022030000065006203000001045520200000650062010000016414202000000004010100000000000040000000000004
  | 8, 8 => 0x160152020000065402202000000080620000000160022030000046440202000000000610400000264402020000005002203000000081620300000264402020000000000002000000004110400000064062000000016402203000001004120300000000401040000026440202000003644020300000600162020000001855201000000180220400000000021040000036440202000006540220100000100412000000000000003000000685520000000008552030000060055201000000000210400000100412020000065441200
  | 8, 9 => 0x600162000000065402203000001005520000000008552030000010041200000000085520300000650062000000000000003000006005520000000068552000000001855203000006005520300000050022010000060455202000006540220300000018552010000001802202000002644020300000008162030000065041202000001041420200000000021040000000816201000005644020400000650062030000065406202000006005520200000000000040000006855203000006540220300000100412000000046440203
  | 8, 10 => 0x18552010000006006200000000685520300000018552020000065402200000000545520100000068552000000060455202000000000000000000600552020000006841202000000000000400000000000040000010414202000000085520000000018552000000000000004000000000610400000264402000000000006104000006540220000000364402030000065402200000006500620100000264402040000060055200000006540620000000050022000000046440200000000000210400000164142000000001855200
  | 8, 11 => 0x654022030000000000001000006005520300000654022030000065402200000000685520000000000061040000000006104000002644020400000000000000000010406202000000185520300000604552020000006855203000006045520100000050062020000046440201000002644020200000100412020000060016202000000180220100000264402020000010014202000000004110400000264402030000060016203000006001620000000054552000000000000000000001640220200000464402020000006006204
  | 8, 12 => 0x8552030000065402202000000685520100000464402030000000806204000001640220000000104142010000005002202000006544020100000000000040000010414203000006544020300000068412030000016402202000000545520200000000021040000005006200000006001620200000000061040000001802203000000640620000000000021040000026440200000001041620000000018552020000001855203000000500620300000104162030000000816200000006540220200000654022020000000000004
  | 8, 13 => 0x401040000016402202000000181620300000164022030000016414200000000681520000000100412000000010455200000000181620100000100412010000010016202000006540220100000068552010000060455201000000545520300000000000010000000855200000004644020300000018022020000026440201000000685520000000100142030000016402200000000500620300000654402000000000040103000000180220000000650062000000016415200000003644020200000104162000000065441200
  | 8, 14 => 0x600552000000036440202000000004010100000008552010000015402203000000685520200000100412020000001802200000000600620000000000021040000065402200000000081620000000654022020000005006200000001641420100000000021040000065440200000000180220100000104022010000001802203000001540220000000160022000000006006203000000000210400000018552030000001816200000000500220000000654022030000015402200000000500620100000464402000000010414202
  | 8, 15 => 0x50062020000005455202000001540220000000068552020000000002104000000685520300000068552030000000806200000006544020200000364402010000005002202000000600620200000000000040000001816200000000000000400000650062030000006006203000001540220100000000000030000010455202000006540220000000364402030000006840201000001004120200000008162020000005002202000006544020200000050022030000006840200000000500220000000650062010000006855202
  | 8, 16 => 0x40000010041204000003644020300000000000000000001855200000000500220000000104162020000010406202000001600220200000654022000000006406200000006540220000000018022020000016414203000000500620200000164142010000006840202000001000220200000000000030000000000000000006500620200000104552020000000002104000002644020200000600162000000001855203000000685520000000154022010000001802203000000000210400000100412000000065006200
  | 8, 17 => 0x104152020000006855200000000000610400000264402020000065440201000000000610400000018552000000046440202000000000210400000464402030000026440201000006540220000000650062000000005006200000000685520200000654022000000001855203000000000610400000650062030000006855203000000685520000000160152030000010014200000000085520300000068402020000065402200000006544020300000100412020000000006104000001040220000000104022010000060016200
  | 8, 18 => 0x264402020000010402202000006001620200000050062020000036440203000000500620300000050062000000000000004000000545520000000104142020000010014203000006005520000000164022000000000040100000001005520300000018552010000001855203000002644020200000654022030000006855202000003644020000000000000000000006406201000006540220200000364402020000001816200000001000220400000654022030000065006200000001600220300000104552010000015402202
  | 8, 19 => 0x30000010041203000000500220000000100412010000065440200000000000000400000018552000000026440203000000081620000000104142000000060055201000006540220000000008162000000001802201000000500620200000160022020000015402200000000000210400000000000030000000002104000000081620300000654022020000065041200000000080620000000650412010000005006200000006544020300000000000010000001802203000001540220300000008552030000046440200
  | 8, 20 => 0x104142030000000002104000000080620300000000000020000065041202000000500220000000008062000000036440203000001540220200000650412020000065402201000001004120100000000061040000006006200000001540220300000264402040000015402200000006540220200000600552010000006406200000003644020000000000401040000001816201000000080620200000008062030000010006202000001041420000000600162010000060455202000006500620200000600162020000001855201
  | 8, 21 => 0x600552000000005002202000000685520300000654022020000016002203000000081620300000000061040000010041200000006540220200000600162020000000855202000006005520100000064062020000016402203000001641420000000464402020000060055203000000185520300000650062000000001816203000000081620000000600552010000065440202000006045520300000164022030000065440203000001040620000000364402030000010002200000001040620100000000021040000060055202
  | 8, 22 => 0x604552030000010406202000000500220300000650062030000036440200000006005520200000000000030000006855200000006001620100000050022020000015402200000000000610400000164142000000005002200000000000000200000264402020000000006104000004644020100000018162020000060455203000001040220000000068412020000000816202000000684120300000018022020000006855203000001000620400000018552020000065402202000001004120000000000000020000001816200
  | 8, 23 => 0x50062000000046440202000004644020200000000061040000010014200000004644020300000464402000000001816200000006540620200000068552000000060055203000000085520300000068552000000060455202000000000210400000000000040000000000000000000684020200000650062010000006406202000000081520200000654402030000000816201000000181620300000000000010000065402203000000185520300000018022020000000041104000005644020400000654022020000000000000
  | 8, 24 => 0x364402020000001802203000001001420100000100412020000010041200000000000610400000050062000000000002104000006540220300000100412000000036440202000000000210400000018552020000065006203000000185520300000464402020000060455200000000185520000000654022020000000816203000001005520300000654022030000065402200000001004120400000008162030000000815203000000685520200000050062030000005002201000005644020400000068152020000005002202
  | 8, 25 => 0x21040000000041104000000000610400000000061040000016414201000006540620200000018162020000010414202000006005520000000068552000000065406203000004644020000000008162030000010016202000000004010400000154022000000065006202000000080620000000000401040000006006201000000000000300000018552020000000000003000000500220200000654022020000015402203000000685520200000018022040000016015200000000081620100000100062000000015402200
  | 8, 26 => 0x68412000000065402200000006544020000000000000030000000002104000000540620200000000000040000001816201000000684120200000000000040000065402202000000000610400000000000000000016414201000000004010000000600162000000010455203000001540220000000068552030000036440201000000685520200000008162000000010416200000001041620100000050062020000005006200000001641420300000008162030000065440200000001045520000000104142000000065440203
  | 8, 27 => 0x18162030000015402202000000000000400000068552030000006006201000006540220200000000061040000036440202000000181620300000104162020000016402200000000540620300000160152020000016015203000002644020300000050062020000065440203000002644020300000068552020000000002104000000004010100000008552020000060455201000001040220200000000061040000000855200000003644020200000060062000000000006104000000085520200000008152020000000040104
  | 8, 28 => 0x604552000000065402200000000004110400000650412020000036440200000006544020200000050062000000065440200000006045520100000164142020000010402201000001540220000000000061040000010014200000000500620200000000000040000001802200000000181620100000068402010000060455203000006540220000000604552020000000040104000000180220300000018022000000000000004000000000210400000000401040000000855203000006540220300000000021040000026440202
  | 8, 29 => 0x264402000000060055200000000185520000000050022000000060455202000004644020200000018162000000065402200000001001620000000018162030000036440203000000000210400000000061040000000006104000006500620200000060062020000001855203000000081520000000600162000000010041201000002644020200000464402000000065406201000001004120300000154022020000001855200000000500220200000100022030000000000004000001600220200000018022030000010055200
  | 8, 30 => 0x21040000010455200000001045520200000000061040000016414203000000000210400000000000040000065440202000000685520300000104062020000005006201000000185520000000018162020000065440202000000185520200000650412010000010414201000000540620200000264402000000065406200000006540220200000600552010000005455203000000180220000000008162000000015402202000006005520300000654022030000000041104000006540220300000650062030000010055201
  | 8, 31 => 0x600162030000060016201000000004110400000654022020000000000003000005644020400000654062030000065006203000001601520000000068552000000000040104000001040620100000018022020000001855200000000500620200000100412010000000002104000000600620000000000061040000005006200000001004120200000364402000000065006200000001600220200000000061040000065006203000000185520200000654022030000006841201000006540220300000164142010000065402202
  | 8, 32 => 0x100552000000065440203000000185520200000654022020000065006200000000500220100000464402030000005006200000000500220200000008162000000026440201000000004010400000164142010000046440202000003644020200000654402020000000000004000000000610400000654402030000065440200000000000210400000600552020000005406200000006540220300000654022010000060016202000006540220100000100062030000006006202000006540220200000364402010000026440203
  | 8, 33 => 0x100412020000010041203000000500220300000008552000000005455200000006005520300000018022000000065440200000000080620400000160022020000001802202000001600220300000018022020000001802203000000180220000000100022020000010002203000000500220300000000401000000010041201000000000610400000008552020000016002202000000004010400000164022020000036440202000001004120300000018552000000000816203000001004120300000604552030000000816200
  | 8, 34 => 0x464402030000010406201000000185520000000000401040000065402203000001040220400000018162000000000041104000000640620200000000021040000006855203000001040220200000018162030000010402203000001004120200000364402020000000041104000006005520000000000401040000001802200000006001620000000654022030000005002203000000185520100000050022010000010455201000001041620200000600552010000065006202000000684020200000008162000000006840203
  | 8, 35 => 0x18022040000000000004000000685520300000000061040000006855201000001041520100000100062020000010006203000006500620200000600552000000046440200000006500620300000650062000000010414203000000085520000000654022020000000006104000006544020000000654022010000026440202000000000610400000100162030000001816203000002644020100000100412020000001816200000000185520200000100162000000000006104000000500620100000104162010000000816202
  | 8, 36 => 0x8162030000000040104000000081620000000018022030000005006203000003644020100000104162000000005006201000001600220000000000021040000000002104000000180220000000000061040000010041203000001600220200000100022000000000000004000006544020200000000021040000006406202000000000000000000064062030000046440203000000181620000000068552000000001855200000006005520200000018022000000060055203000006540220000000654402000000065041203
  | 8, 37 => 0x464402020000001816202000006544020200000008152020000010416200000000000000400000008152030000010406204000001641420300000054552030000000855203000006005520300000000401040000010002201000001040620200000104062030000016002204000000180220000000600552030000000855200000002644020300000654402020000065402200000000684020000000100412000000000002104000000000610400000164142000000015402203000000500620000000008162020000001802202
  | 8, 38 => 0x650062030000010006200000006500620000000000061040000000000004000000500220200000008162000000001816200000003644020200000000061040000000000004000000000610400000008062030000000000003000001641420000000264402030000001802202000000004010400000154022000000000002104000000000000400000654062000000006815202000001040220000000068152030000000816200000001540220300000008552010000065406202000006540620300000050022020000001802202
  | 8, 39 => 0x68152000000010041201000006540220100000654062020000000816200000000180220000000054062030000005002202000006540220300000000401040000010006201000000004110400000018552000000006406200000001641420200000008162000000010041203000000181620000000000061040000001816200000006500620000000018022040000000040104000006005520000000654022030000065041200000000000000400000018162030000001816200000000000000400000100162030000000006104
  | 8, 40 => 0x100412020000060016201000000081620200000654022030000016002203000006001620300000154022020000006406204000001641420300000050062020000016414200000000681520000000104022010000000000004000006540620000000604552030000000815200000000185520000000000000000000010416203000000000210400000008162000000065006202000001040620000000000000040000060055200000000185520300000018552010000006006202000006005520300000654022030000065402201
  | 8, 41 => 0x654022020000005002203000001004120400000164142000000010041200000000080620000000000061040000001816200000000000000400000000021040000010041204000000000210400000008062020000010406200000005644020400000000000040000001802202000006500620000000050062020000006815201000000684120000000464402010000065440200000000180220000000604552030000001816200000000500620000000000000040000065402201000000500220300000364402000000000816203
  | 8, 42 => 0x4000000500620300000000061040000000002104000000000000400000154022030000000000004000006005520300000000021040000006855203000000000610400000000061040000000000004000000000610400000164142000000000000004000000004110400000650062020000000040104000000000610400000600552000000000000004
  | 9, 0 => 0x30000000002102000000000000400000000000000000000000001000000000210300000000551010000000055102000000000610200000000021040000000000004000000000610200000000021020000000002102000000004110000000000061010000000002103000000004010200000000021000000000055100000000005510100000000411010000000041103000000005510000000000021000000000002101000000001410200000000551020000000055101000000000210000000000151000000000002103
  | 9, 1 => 0x151030000000014102000000001410000000000021000000000055100000000001610000000000061000000000006101000000004010100000000551000000000006101000000001610300000000061030000000055102000000000610300000000551030000000055103000000000210200000000551000000000040103000000001510300000000411020000000041101000000001410000000000061020000000002101000000005510200000000000040000000055102000000000610000000000161030000000006103
  | 9, 2 => 0x61020000000040102000000001510300000000141020000000002100000000000610300000000141000000000055101000000000000100000000161020000000014102000000000610200000000411010000000002102000000000210000000000551020000000041103000000001410100000000411030000000002104000000004010000000000021030000000000004000000000610300000000151000000000014100000000004010300000000551020000000055103000000005510000000000401020000000015101
  | 9, 3 => 0x21040000000055102000000005510000000000021010000000002103000000000210200000000151030000000014102000000005510300000000411020000000002100000000001610100000000061010000000006103000000004010300000000000040000000002100000000001610300000000061030000000016103000000000210200000000151030000000014101000000001410200000000021020000000000003000000005510000000000000040000000002102000000001510200000000161010000000041103
  | 9, 4 => 0x30000000006103000000001510200000000401030000000055101000000000000100000000021020000000055100000000000610000000000401000000000006103000000005510200000000061020000000000004000000004110200000000151030000000000000000000005510200000000000020000000041103000000000210000000000021020000000055100000000000210100000000161000000000041102000000001610300000000061030000000055100000000001510100000000000040000000014100
  | 9, 5 => 0x411000000000014101000000000610200000000401020000000002102000000005510300000000021000000000002104000000000210200000000021020000000002103000000000210000000000411030000000000004000000001510300000000411000000000006100000000005510200000000401000000000002100000000005510000000000061010000000014100000000004010100000000061030000000002103000000000000400000000551030000000055101000000001510000000000551010000000055102
  | 9, 6 => 0x61000000000002102000000005510000000000411000000000041101000000000000000000000151030000000006104000000004010400000000061020000000006102000000000610300000000061000000000040102000000004010200000000401030000000040100000000001510000000000411020000000016103000000000610300000000161000000000055100000000004010400000000141010000000000004000000001610000000000061000000000006103000000000610300000000401030000000002100
  | 9, 7 => 0x401000000000000004000000005510100000000000040000000055103000000000210300000000151020000000002102000000000210300000000021010000000041102000000000210200000000021020000000016102000000000610200000000000040000000041104000000004110200000000411020000000041103000000004110000000000021000000000040100000000001510000000000000000000000002103000000001410300000000141010000000002100000000000610200000000161000000000040102
  | 9, 8 => 0x411000000000055103000000004110200000000551010000000055102000000000000400000000061020000000015102000000001510200000000401020000000015103000000001510000000000021020000000016102000000004010100000000061020000000006100000000005510000000000401000000000055101000000000610400000000021040000000016102000000000610200000000061020000000016103000000001610000000000061030000000006100000000000000400000000021020000000006100
  | 9, 9 => 0x411040000000015100000000000000400000000161000000000006100000000001410300000000000020000000041102000000004010300000000161000000000006100000000000000000000000061020000000040102000000004110200000000551010000000016100000000000610400000000401040000000055103000000000610200000000401020000000041102000000001410200000000021020000000016100000000004110000000000551030000000006102000000005510000000000401020000000002104
  | 9, 10 => 0x151020000000002103000000001410300000000000040000000016102000000000610200000000061000000000040100000000000000400000000551030000000002103000000000000400000000061040000000015102000000001510200000000000020000000014102000000000610000000000151020000000055102000000001610200000000061020000000002101000000000210300000000000040000000006101000000001510000000000411020000000041101000000000610200000000151030000000002100
  | 9, 11 => 0x21020000000055102000000004010100000000551010000000002104000000000610000000000061030000000006101000000005510300000000151000000000040103000000000000400000000401010000000041104000000005510000000000161000000000006100000000000610400000000551030000000000004000000005510000000000551000000000002101000000000210300000000021010000000002103000000004110000000000000030000000000003000000001510000000000000040000000014101
  | 9, 12 => 0x4000000001410000000000551030000000000004000000005510000000000061040000000006102000000000210300000000000040000000015103000000004110400000000021030000000016103000000000610300000000141030000000006104000000000000400000000401040000000000004000000000610400000000551030000000055100000000000000400000000141020000000000004000000004110300000000411010000000002104
  | 10, 0 => 0x300000000000010000000000003000000000000300000000000040000000000003000000000000100000000000000000000000000000000000000200000000000040000000000001000000000000200000000000020000000000002000000000000200000000000000000000000002000000000000000000000000010000000000002000000000000400000000000020000000000002000000000000300000000000000000000000000000000000000000000000000030000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 10 s ws hint
  | 1 => checkCutEntry dom_95 roots_95 10 s ws hint
  | 2 => checkCutEntry dom_119 roots_119 10 s ws hint
  | 3 => checkCutEntry dom_111 roots_111 10 s ws hint
  | 4 => checkCutEntry dom_63 roots_63 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 81 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 81 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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
private theorem z7_384 : ∀ i, 384 ≤ i → i < 394 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 384 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 394 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)))))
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
private theorem z8_416 : ∀ i, 416 ≤ i → i < 418 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 416 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 418 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 64 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_64 : ∀ i, 64 ≤ i → i < 80 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_80 : ∀ i, 80 ≤ i → i < 96 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_96 : ∀ i, 96 ≤ i → i < 102 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 96 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 102 → Z 9 i = true := (range_split (range_split z9_0 (range_split z9_16 z9_32)) (range_split (range_split z9_48 z9_64) (range_split z9_80 z9_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 11 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z11 : ∀ i, 0 ≤ i → i < 1 → Z 11 i = true := span_ok (by decide +kernel : span (Z 11) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 11) : ∀ i < NN s, Z s i = true := by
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
  · exact fun i hi => z11 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 11) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 12 := by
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

theorem low_127 : Lower dom_127 roots_127 goal_127 12 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (22685496516820411124169015536955888983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [14, 1]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [11, 16]⟩, ⟨.not, [17]⟩], 18⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 12 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 12 ≤ t := by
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
  show 12 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_96941__k12_aux

theorem PEqualNP.Outside.V_meta_96941__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685496516820411124169015536955888983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685496516820411124169015536955888983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96941__k12_aux.upper, PEqualNP.Outside.V_meta_96941__k12_aux.lower⟩
