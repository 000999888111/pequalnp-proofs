import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128379__k11_aux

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
def goal_13 : Nat := 0xaf05af05af05af05af05af05af05af05af05af05af05af05af05af05af05af05
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_37 : Nat := 0x3300000033
def goal_37 : Nat := 0xa5a5a5a505050505a5a5a5a505050505a5a5a5a505050505a5a5a5a505050505
def roots_37 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_41 : Nat := 0x30300000303
def goal_41 : Nat := 0x55555555ff55ff5555555555ff55ff5555555555ff55ff5555555555ff55ff55
def roots_41 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_14 : Nat := 0x5555
def goal_14 : Nat := 0xcf03cf03cf03cf03cf03cf03cf03cf03cf03cf03cf03cf03cf03cf03cf03cf03
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_35 : Nat := 0xf0000000f
def goal_35 : Nat := 0xdddddddd11111111dddddddd11111111dddddddd11111111dddddddd11111111
def roots_35 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

def dom_38 : Nat := 0x5500000055
def goal_38 : Nat := 0xcfcfcfcf03030303cfcfcfcf03030303cfcfcfcf03030303cfcfcfcf03030303
def roots_38 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xef01ef01ef01ef01ef01ef01ef01ef01ef01ef01ef01ef01ef01ef01ef01ef01
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xedededed01010101edededed01010101edededed01010101edededed01010101
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xddddddddff11ff11ddddddddff11ff11ddddddddff11ff11ddddddddff11ff11
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xa5a5a5a5af05af05a5a5a5a5af05af05a5a5a5a5af05af05a5a5a5a5af05af05
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xcfcfcfcfcf03cf03cfcfcfcfcf03cf03cfcfcfcfcf03cf03cfcfcfcfcf03cf03
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xededededef01ef01ededededef01ef01ededededef01ef01ededededef01ef01
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xeeeeddddee00ff11eeeeddddee00ff11eeeeddddee00ff11eeeeddddee00ff11
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeeeeededee00ef01eeeeededee00ef01eeeeededee00ef01eeeeededee00ef01
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_13
def pairsG : List (Nat × Nat) := [(1, 0), (4, 0), (1, 9), (5, 13), (12, 8), (12, 13)]
def r1sG : List Nat := [1, 4, 1, 5, 12, 12]
def r2sG : List Nat := [0, 0, 9, 13, 8, 13]
def mpG : Nat := 0x3f
def pool6G : List Nat := [5519116861440]
def xsM : List Nat := roots_13.map (· &&& dom_13)
def goalM : Nat := goal_13 &&& dom_13
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb9ef265f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300c0c2222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 14 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30e8d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ca2c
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
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_13 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_13 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_13 roots_13 goal_13 4 := by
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

theorem low_13 : Lower dom_13 roots_13 goal_13 4 := S_13.noCircuit

namespace S_37
def pairsG : List (Nat × Nat) := [(1, 0), (4, 0), (5, 37), (33, 32), (36, 32), (33, 37), (36, 37)]
def r1sG : List Nat := [1, 4, 5, 33, 36, 33, 36]
def r2sG : List Nat := [0, 0, 37, 32, 32, 37, 37]
def mpG : Nat := 0x7f
def pool6G : List Nat := [5519116861440]
def xsM : List Nat := roots_37.map (· &&& dom_37)
def goalM : Nat := goal_37 &&& dom_37
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8df49ac66d69e35047a926582efdd135
  | 4, 0 => 0x2efdd135
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4400000044000000033c000000003300000000c0000000c2200000022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x469910cb06883
  | 4, 0, 0 => 0x883
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 38 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x2907a1e2b2d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd83c9f3264
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_37 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_37 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_37 == dom_37) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_37 goalM u ys) : RunD dom_37 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_37 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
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
  scr dom_37 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_37 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_37 roots_37 goal_37 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_37 goal_37 := by
    have h0 : isConstB dom_37 goal_37 = false := by decide +kernel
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

end S_37

theorem low_37 : Lower dom_37 roots_37 goal_37 5 := S_37.noCircuit

namespace S_41
def pairsG : List (Nat × Nat) := [(1, 0), (1, 9), (41, 9), (33, 32), (41, 40)]
def r1sG : List Nat := [1, 1, 41, 33, 41]
def r2sG : List Nat := [0, 9, 9, 32, 40]
def mpG : Nat := 0x1f
def pool6G : List Nat := [45256758263808]
def xsM : List Nat := roots_41.map (· &&& dom_41)
def goalM : Nat := goal_41 &&& dom_41
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x80d00bcb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30300000000c0000000c020200000202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 42 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x729f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x62c6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_41 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_41 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_41 goalM u ys) : RunD dom_41 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_41 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_41 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_41 roots_41 goal_41 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_41 goal_41 := by
    have h0 : isConstB dom_41 goal_41 = false := by decide +kernel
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

end S_41

theorem low_41 : Lower dom_41 roots_41 goal_41 4 := S_41.noCircuit

def isoMv_14 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_14 : Lower dom_14 roots_14 goal_14 4 :=
  lower_iso isoMv_14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13

def isoMv_35 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_35 : Lower dom_35 roots_35 goal_35 4 :=
  lower_iso isoMv_35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13

def isoMv_38 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_38 : Lower dom_38 roots_38 goal_38 4 :=
  lower_iso isoMv_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13

theorem low_15 : Lower dom_15 roots_15 goal_15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_14

namespace S_39
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (4, 0), (2, 34), (3, 35), (5, 37), (6, 38), (7, 39), (33, 32), (36, 32), (33, 35), (33, 37), (36, 37), (36, 38)]
def r1sG : List Nat := [1, 2, 4, 2, 3, 5, 6, 7, 33, 36, 33, 33, 36, 36]
def r2sG : List Nat := [0, 0, 0, 34, 35, 37, 38, 39, 32, 32, 35, 37, 37, 38]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [7726763606016]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 4 => 2
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdb6b3943630cbc93
  | 5, 0 => 0x9b5b93198fe2317a3e9727f52b6625b42b3eec7d
  | 6, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000aaaa000000aaff000000000f0000000ff0000000f0cc000000cc550000005500000000ff
  | 0, 1 => 0xfa000000fa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x5214432104
  | 5, 0, 0 => 0x53214583265032604753265532605
  | 6, 0, 0 => 0x53264
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfec4db1fc00d1bcb900dac9380ff
  | 0, 1 => 0x3ff5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe1cb0ffe071fe3824d88d3c007
  | 0, 1 => 0x3cf0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
  | 4 => 8
  | 5 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf027716ecb872bd776e5fe7b6ec2c0b33694e4722d5445f014447681031aa926
  | 5, 0 => 0xa7119739a58940fea25e47988ac538fc76e5fe7b661cc8035e2627a44c934d073bfcf2ea385d57c4195b4b5b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1a1002100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x8d84
  | 5, 0 => 0x3ebeff
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_37 roots_37 5 s ws hint
  | 1 => checkCutEntry dom_38 roots_38 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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

namespace S_43
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (1, 9), (2, 10), (2, 34), (3, 11), (3, 35), (41, 9), (33, 32), (33, 35), (41, 40), (41, 43)]
def r1sG : List Nat := [1, 2, 1, 2, 2, 3, 3, 41, 33, 33, 41, 41]
def r2sG : List Nat := [0, 0, 9, 10, 34, 11, 35, 9, 32, 35, 40, 43]
def mpG : Nat := 0xfff
def pool6G : List Nat := [45256758263808]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 27
  | 5 => 16
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf7ee9251f036248feea3f8e0e90be5b1d74b50a8d5cfd886d27c8c12d0ea6063c9c8bca4bc0e117bbbba077aba27dbcb89d3d66a7fdbcbec6e96973d6b3b80c86aff7d04643fe0224d45e4874b5faed74144b9063ed274e431234bad2d87b6ed1d8802c61bcf60a808de1b29
  | 5, 0 => 0xf14aad25eaf21b61bda03d2abc0e117bb9e75b0cb1a546b7a82f04c788bebc247b039cff6aff7d044f517d914d45e4873869959f36835fef1ecaff54126ce0d7
  | 6, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000c0cf0f00000f00a0a00000a0aa0a00000000f0f00000000e0e00000e0ee0000000e00c0c00000c0c
  | 0, 1 => 0xf005050000050500f0000000ff0000000f003030000030300000000f0f0000000000ff0a00000f00
  | 0, 2 => 0xf0a00000f0af0c00000f0c10100000101f0c00000000d0d00000d0de0e00000000f0f00000a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x15aa460a20430c0e46080a483004430c0540154f41b00e4181cd46156a4180a941a005431c05430c404300a44188204
  | 4, 0, 1 => 0x1b014430cab4300aa41880d46440549b00541b1cb4601ca41b2404600aa41956d4
  | 5, 0, 0 => 0x1d9802a806c101003615680600aa438d802a8d802b946c0148a61b00551b0055280c301506c100aa01b00e400d802a00602b5203600aa3ab0055
  | 6, 0, 0 => 0x1b0054
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffaf80fe5f80f80fffc8007a
  | 0, 1 => 0x1a37fc80f8507f07ff80
  | 0, 2 => 0xfe5cfa000c8007af80fe5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf78ffcae4a40f50afc8aca78
  | 0, 1 => 0xac51b353cac5870af003eec
  | 0, 2 => 0xeecefc503e50f7ba50ff4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 23 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 23 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 23 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 23 then wireAt i else 0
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
  | 4 => 15
  | 5 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf8912180eaf21b61e09b6446c01780ecbda03d2abc5bab33a940a0569940ec2f7f92c8017da013c77028c2ec63bc46fb565595673869959f36835fef
  | 5, 0 => 0xde0dcf38c26cf6d0baa424b4b4f5a5f5859934fd54429f0f4c77250b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x25fa
  | 5, 0 => 0x78
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 4 s ws hint
  | 1 => checkCutEntry dom_41 roots_41 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 27 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 27 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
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

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 7 := S_43.noCircuit

namespace S_45
def pairsG : List (Nat × Nat) := [(1, 0), (4, 0), (1, 9), (5, 13), (5, 37), (12, 8), (41, 9), (12, 13), (33, 32), (36, 32), (33, 37), (36, 37), (41, 40), (44, 40), (41, 45), (44, 45)]
def r1sG : List Nat := [1, 4, 1, 5, 5, 12, 41, 12, 33, 36, 33, 36, 41, 44, 41, 44]
def r2sG : List Nat := [0, 0, 9, 13, 37, 8, 9, 13, 32, 32, 37, 37, 40, 40, 45, 45]
def mpG : Nat := 0xffff
def pool6G : List Nat := [45256758263808]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 4 => 15
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf482d151e9711abbc4097c19a28e472295edfde595b0734f8325b32f802d4c586d99e3ad695fbfe75c81ec145c6f3c764c184686346b5c720a4382de
  | 5, 0 => 0xddb0cf78b77acba7a8aa46bba69388dd9877aea98ccd95957fefc1c26d6501a257d93220
  | 6, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888a2220000222288880000000030300000303cccc0000444730000003300c0c00000c0c111100001111
  | 0, 1 => 0xcccc0000888800000000033cccc0000c0c331100003311cccc0000cc0000000003333cccc0000000222200002200
  | 0, 2 => 0x323200003232
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188264484ce45b42645a42044b02041040a44880444b0264104a045a4c441188a4484c84104c74118a44188204
  | 5, 0, 0 => 0x91402656a44132a44130140910408f48826502d21320041329009118880104c54
  | 6, 0, 0 => 0x488264
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1d555d55405545ffe2f0e0aabaaaa2
  | 0, 1 => 0xff5d001ffffafae2ffe000bfff405540
  | 0, 2 => 0xffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xccccdccc103367ff33f0eccc983323
  | 0, 1 => 0xffdc0003ff98f3effffc00efff10ccdc
  | 0, 2 => 0xccdc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 17 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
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
  | 4 => 20
  | 5 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc8943edbbbebc898b55469d2b1f91fd6a403d7dfa1f077c09ea7503d96742cca90d2d7508f65b7a07bea800779d9e81e6fd065af5d674b9b5d45a58f53d3f06547b9d60d44e390f217fe20a2091c5f7f
  | 5, 0 => 0xda2fe0cab2d38d4eb229b2e990d2d7508c23bb3080b37b3d8009a0d86f5bcf956be951bd5044673d47453ff3376cf2bb1ab71f56111e74520d5ee7a6
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x202100061008010000001000000a100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xb9640d3130a2688
  | 5, 0 => 0x4924944a3b6
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_37 roots_37 5 s ws hint
  | 1 => checkCutEntry dom_13 roots_13 4 s ws hint
  | 2 => checkCutEntry dom_41 roots_41 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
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

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 7 := S_45.noCircuit

theorem low_46 : Lower dom_46 roots_46 goal_46 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x550000005500, 2, 10)] (by decide +kernel) (by decide +kernel) low_38

namespace S_47
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (4, 0), (1, 9), (2, 10), (2, 34), (3, 11), (3, 35), (5, 13), (5, 37), (6, 14), (6, 38), (7, 15), (7, 39), (12, 8), (41, 9), (12, 13), (12, 14), (33, 32), (36, 32), (33, 35), (33, 37), (36, 37), (36, 38), (41, 40), (44, 40), (41, 43), (41, 45), (44, 45), (44, 46)]
def r1sG : List Nat := [1, 2, 4, 1, 2, 2, 3, 3, 5, 5, 6, 6, 7, 7, 12, 41, 12, 12, 33, 36, 33, 33, 36, 36, 41, 44, 41, 41, 44, 44]
def r2sG : List Nat := [0, 0, 0, 9, 10, 34, 11, 35, 13, 37, 14, 38, 15, 39, 8, 9, 13, 14, 32, 32, 35, 37, 37, 38, 40, 40, 43, 45, 45, 46]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [7726763606016]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 2 => 1
  | 3 => 10
  | 4 => 263
  | 5 => 895
  | 6 => 1012
  | 7 => 290
  | 8 => 22
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa7cdd06f
  | 3, 0 => 0xfe36ef7ad79cbcc6d54efa62d0800797ce2f3a56be4fd1bb6d4ad782460f4e20201c41781ef2d0a7
  | 4, 0 => 0x35eef1b335299adf3015a3f22f909fef2f69116f2f27fed02ee2b1a12ec283722e05dbd12dfaad922d6034282c64c97b2a5079e429172f7228c9af1326ffd335269ac444267fa99625a7e7642527a40b227359d020b06dcb2047b8ac1fd0e4701eb2f2da1d118aba1ca22dbb1bb3c0ba1b3f511019dbe7951647f5d1145968b413c5842b12b093851234ea4512167fb811b528d8115844b210951a691083d714106e2a810f72bfd40e2614270d7f862a0d7c5a3c0d3c8c120d38ad270d2ee20b0d12a44a0c3be45c0c38fca50af3635f097bc2920923242f087df73f08404a83069a2d52058971d5051de6b90403523701f28d180104cff1004ef3ee000a1c6c
  | 4, 1 => 0x739a648b7395eec97311343a72ce5ec1708d49656fd998186f3e289d6ec9cf606da9bd706c7b6dc56aba28c26a92b8c16a5dce8f68c73d5e66c09980641f95386411669263f52677634e987a633d6bc96272478160efca9b5f0352a05de4c06a5dc8d1225cde59ae5a152ebc59c0a8f158e64e2658d2a90d581ebe1e571f428a56bcbd3556a3e522545cf978544af3b251f1ea174f91ccf74ec1bcfe4db06fb84b03b0c24a18b21249d6d794496d145448c2570347c2a6de4697db754319307f41d0ac4c40564bed3fd83fb23f11084e3ec21a3c3c6fa1e73b9f71163b810fa03a80851339167a39383267f6374ea0b237463b09374249743663615d365b19a2
  | 4, 2 => 0xb1abb687b13b8fc7b0f4b7c5adf7fbf5adb34da4ac7f769fac237ac8aa5a2367a9e111c4a9ac3af0a8e1653ea6f86bf5a68d08dca643a3e6a616b172a54bff50a5357a02a44a9fd8a3683629a2d57c31a21ff019a2055381a081b2d69dc440cc9d19c3d99c71c3639a5bb8e499a7cdf5993061a796515e93959b7fde94b9ace09494fa8993485b5291352da1907ae175900e0ce08fd3af6e8f85b08d8f57a2aa8f099ce78d7f530c8c1157a68bfedf288b3cea088a64d3c5899aff3589289a718893823d8567a503826a2df381b793ee7f47e2a47ecb79947c4ebbe67c370c8d7a96367079397a8f7864d0ad7810555d77f39a98778dfa517531dfd973b7c237
  | 4, 3 => 0xf8feaf43f8c86e25f5ac14f9f5208524f48515a9f42af757f26303a7f0500da8f0209aa3ee2fc337ee1ebe12ed7307caed317da2ec7ccbfaead9d132e98e9b7fe9668244e81618b3e6f50acfe68e3efae5d3afafe272038fe1376f8adef1e96ade18cd82ddf67ebddc2b2cf1dbead22edbd6647edaf544c3da66deb3d94fc688d89dd35ed81859fed52f9477d4cc5d77d3b4387ed3819498d36f162ad0d327acd04a9dcece33e2fdcd1d5e02cb240f0ccaa5574bc8e49ff9c6d31b6bc6840406c61d1033c5403ed6c51f2cbec39b3943c1d84d3ec045a420c041fbf0bea4598cbe59b520be4578e1bbbea7a7b7c571dcb6a22e06b5cb2441b594ddc2b4576e98
  | 4, 4 => 0xffe2c4f7ffbd0785ffb02414fe8de728fdfe26adfd2156e5fbe7102d
  | 5, 0 => 0x10e1987f105561df1039379e0ff3f87b0f6e2a6a0f660e890f5a86640f2effec0e5720b20deb3abc0d5a60930d56c1f40d2784870d04a3490cc501bd0c8bd04c0c3be45c0c151db00be396350bac56f30b19b3030aa032150a78a5e60a3aaddb099f511d09992b4909564bbf09096d0008ac0660078fa039074f55720713e2bb06e43e79066ee75b0647f773063b70d805d2f4c6054c8cc6053c26700527da6f0509aa2e04f93c6804c0c25f0494df28043ed80903e7147603db3b38038daf1d0364512d03127a190308aefd025d6042024d845702430832021eaba20215b14e0212c99701e2ef2a01a4ab72014c2ccc00e5ed3d00cdfd4f003396c20029ac48
  | 5, 1 => 0x223df83621ce6fad21a8921a2096f7811fb113fc1f9c9feb1f78654b1e462d8a1dda905d1d77595d1cfa3b4e1cb65aae1c6033db1be771ea1bb3c0ba1ba866d61b479b091b47251b1b1065d51b0170fd1aed034d1a84ca401a73f1aa1a3f1ad619e7544c19dbb31f197e2392196cb31719356e9b190d9ad618fce80c1896566418838b7517b4e6e117b0ab71178b4bdb1774e93b16dedee31678959a16392f8d15dedf3615c859e81591a9dd157d082d1553fdc415184ae514ad6d4c14a3db3b14999645146f3c561445b0d6140ea10913fb160f13c5f6e113ab90a0139852f61357d9a61323538112f6c84612eb57ac12c93027122cf2f011de774f11b0936e
  | 5, 2 => 0x342e19293412f73433698c5333271255326b2d243226691131793e08316d3cf930af160930a6d39f30588b8d3015a3f22f3739722eec95062ed820f52e2d33462e0c34e82dba50692da21ef12d4662062d2007fb2cef91142c6034112c51878d2c4dcda32c34e6942c047e162bf4e3e52b9712932b38b7eb2b0367d12aa4fb9f291ca15f28cd9b9a289683e52811904827f4a08d275797d0274d13e026a685e32660760a2634262b2627bda825cef41f24d628d724d00ea724b88937247fba3d2425f09324236268241353c7240769552405ec622402ae8523f74d4b23dfa8c323d47a8423cf2bd323a040a922929657228537c92260b0e52245652322428f31
  | 5, 3 => 0x449b89f044920c134473095d4401f61043fdd2d443d592f443d08b0543bdeda2438e5667438a3caa4337392b4324b8a44304162642f915c4425677a94211e6c441bbedcb4184152f4127310941156c0f4110a5184102565d40e7c57e40e24fa040dd7db440d3aa5f407ae45a3fd83fb23fb0a4863fa6a94f3f10107c3edef36a3ed3030b3ec6c2e33e13776c3df4018e3d798ddd3d54ef743c8597513c71a8673bd647aa3bb6eef23b0d43c63b07b6e038fb098e38e940ec38c348ef38b7e6833875927937b86dad3765cc1c371a0e623716e3ec36c9b9f836c584ba36b29da536757d7f35f8009635d42c1235d31ebc35c9017e35b20ca43527a8be345f22d8
  | 5, 4 => 0x5642e3d9562b3fa555d9ddf155bda0305576d3bb54e3f88b54decc0754cce00f54c25c1f54ba3caf544b108f536787265323cb9e5304e375520e865651ca4f7051834849517adce75128f325510f251d50c6e4d6500d447f5001f1944ff90d884f84c9504eabad684e8d6d614e895ea34e115cd84df3fb4a4dd42ad64dd0a1fe4dc46c3e4d5fbb2c4c88ddfd4c7db2144c6944644c01b5bd4bf878a64ba1f0734b7b6fdc4af9be994aafb27a4a36c66a4a27271e49e2a66e49e19abb49d6d79449afcbd7496a3bf5496267ea47cd4b244701696846f54e7b46d03edb46a922934643a326462fbcce45cc52cb458ae220455f3d5d4509dae3450299b544d0fda1
  | 5, 5 => 0x6894d7e367d748c7675deec066d2220e66c91ee36676a01d65b3650a6565604e654d29a164eefc6d64cfcaa564bdd73d64afa643648fc95a641c8e8b638ad1f06386919963838a6262f5e38d62d73c9e627cebc7624a6cb3621557b761ae46ff61897b8b6156aaf76125a4e460d76d1c60b37a896027f0e86000d7da5f405fd65f3d729e5ec2a31d5eb5c00b5eb19df85ead68ba5e259a605dd459475dc45d885d8c28495d80bf2d5d0fabe05ce59a4c5c9a66725b6cb1185b64c2f65b3b72d65af8a2ed5adfe62b5a217b655a1f663b59f9622a59ed7aa759eb338459cef369595cdc0858e2185358d2c5ea58a9a9e257a7436d5787eab55778234b5669b09b
  | 5, 6 => 0x7dd496c57dcf6bf87dcb8d0d7dc1c1f17d9d7f2a7d06974b7ccec4427c277b607b8ef4c679b604157915c9cf7910d72578c7c40c78c09fd87843fae57831a87777d1577d77d058ed77b352ca779fc6057762fe60775ec92277387ca075eb137975e5bdb875399a9b7521af967513be257496321d74398e75730f1c92728657d372856cfe723aac5e722888d871f7257171d5b9707197afd7715a50057131726a710d8fe07075a4dd70700362706f9a1b704303fa6faacf1b6f20c70e6e9106936e900c036e3e9d9f6d44d3196d43fb8b6d341f286c343c946c1718686bb6f5466af3a99d6a92b8c169f1d39069918f296962b39069620069692da67e69072b43
  | 5, 7 => 0x8ee92f188ee018558eb102e38e74675e8e4625db8da46aa08d137e0d8cb7b3ed8cace57d8c5757f28c46a0a08c2b2b858bd230f68b9ae29f8b06b8428b0170888abdf5a38a7ba8328a7844da8a6ec77b8a49103f8a3f283a89827c5b88c92f8a8817a8e787f4cf9587edb94c87ccb2fd87b0b5148788daaf874266fb87052f2d86e3dd3786db470f869646e48690bf83868ba98c8654ae678641d4f88595e0fa8541f26484ec489a84586411841fb92b83c27ff483925a2c8343736b832b80f982ff8960828b6634824808be816e27f8815f63cf8142f9f08127fa4f81010a6780ba3d0980326dbf80059fba7ff99c987eb8f40d7ea627ba7e0f3a227e0201f8
  | 5, 8 => 0xa033f0599ffbf1559ff193079fbadeb69f8607e29f7735959eb3a0239eb0603f9e98bbb79e8d8d789df292b79de4e25a9dbed1d29d07f55e9cd86e7c9cd238e79b69ddac9ae359ca9aba7fe29a5bd5c19a58d4809a5622a29a31783f99aa0f589942031b992546ca991fdec198e50b6398db1b3a98d35ff398ada688972da42a971073ee966b3d84963ac74a960916ce95ba83f1958024aa9547dd5f9535cd4c94fcdbee93e69b0393e336b593c6adca939e0dbe930c5820930649ca930639b692c3adf892b878c7924b90559204d67391a431ff91965456918bd066916d52e991434db190df0d4d90ab340c9063c4569046764a8f42d75b8f4244ce8efec3ca
  | 5, 9 => 0xb2638c32b2367e20b22d9491b1e3b289b1e115c3b1987499b148ecd0b108de83b01e29beafb262f3afa3e834ae73a0eaada5df36ad596068ad568081ad0281cdacebd891aca0225dac866e27ac47d0afac3250fcac13ef86abf99460ab967463ab8cee05ab1d4367aaffc19faaaa0f57aa920ae6aa6276c1aa440523a9eeaf23a9d45501a9cfe483a9b20ba0a95a40d3a8c547dca8bab181a8b80bc0a85b31e5a859e0b9a8117dc3a7df41b4a7d9b919a7d91aefa7d5295aa7c1105aa7ae4e86a7675490a73daf6da7155cb9a6edf988a679c001a673cd08a638b61aa58804f3a58500a3a4f01c85a336d4ffa2adb381a293b7e7a241285aa0f2c943a0a883d8
  | 5, 10 => 0xc6cb023bc6b18b9ac66c30bfc568c56ec54a7a81c51f2cbec4f9b7ccc4efd95ec4b8fd93c4889937c47967b9c3b03d77c3702c91c3413256c308117dc2c6cf26c2c43893c2b592cfc1e298cfc1c86751c1c5c190c17669d8c16b722cc11f3393c111a12fc038f637c016020dbf91cb8ebf549ce4bf28d295bf268f01bf157ce7bf00408fbed8893ebeb9529fbe434f9ebdfdd255bdd39909bdb08b37bbbb6951bba269e6bb9690a8bb8351b9bb795aa7bb1a0bc8ba69b77aba007f13b9fff43ab9aa2e4bb9761cfab959e440b7be160fb79561c3b6b42a05b62cb4a7b578c9b8b5341b45b4a0ed37b47e267eb46f3355b3ac1065b35d472bb3141551b263efe1
  | 5, 11 => 0xde0593c6ddf1e953dd12b57adbdeb7d8daf0ae75daae56a1da9bf9b5da4691a2da1f56ffd9be8b32d925f5ebd925dd5bd87ce50ad7db9ab2d77d57add7537966d60972d3d5fccff3d597a1a4d4e3c3c5d4cbb65cd4b2751ed4b01fb6d4a44678d488065dd47ba222d46818c8d3d04bafd333cd46d31b17e2d30b594ad2a6a838d2681d24d1b03170d13e7e23d0286a5bcf2887c7ced030f3ce77a050cd713994cce61ec3ccb95bc8cbc83811cb1529d9cb0f6773caa62a69ca1bc0c3ca17eaadca119c20c9df617ec9b9f669c9792e0cc948e31cc91c8000c8b19e04c86456e6c82fc821c7f2de8ac7cae4cfc784148dc776757ac74f9d1bc736c508c7360eca
  | 5, 12 => 0xef109f24ef04c909eea9a09cee68bafaee16968aedc82f86ed90176aed3966c5ecc9ec73ec190f1aec13320febc6a2d4ebb73539eb499c3deaf25e11ea618932ea16b7b1ea04c449e9cc5a75e8f7b093e8bec3bbe8a33543e880ae52e7939188e79159bfe6f5340be6f50acfe6f06630e6ed4f88e6e2f2c9e6d06897e66f3cb2e5fa6795e5c4bfbfe51cbf49e4874ce2e44aa21de43e5b5de35bb5cae30bdc2de30b4a94e2bdd3a3e25698ece21620c4e1db5d8de17aa2dee1648951e1547819e120294be1180a83e0a7dbb8e06c77fee043ce32dffa1b24df686871df551e7edf22204ddf035b83ded5a17fde7e26c2de43e4e4de3c9d56de2120dcde18cd82
  | 5, 13 => 0xfffb0558ffea8290ff9c7ccdff88a094ff8779d1ff86e22cff69f698ff5975ecfed86e00fe99c9c5fe9798c4fd67dc62fd447928fd026a7efce50031fccba7c5fc1429f4fbc7ab26fb8be075fb898eeafb734ffdfb571743facec120fa9143c8fa62170bfa5d8123fa40f1cdfa2ddf1bfa20fce2fa04bf21f9e11379f9d68f89f9c0ae1af9bb7a57f9b1a021f96ea697f94725e6f8d0c17ff8b86a74f80bb9b2f72ed6acf6785f76f589f106f52a7285f4ec6da8f4ebb413f467b41af3d6f90ff3b6a468f36a259af2a72151f28dcdedf24a73d4f1a73995f18c6124f12444d0f0ff5c11f0fcb650f0562853f027e6d0efdac28aef9980b2ef8e5273
  | 6, 0 => 0x1053e4ff102f107310211242100a157b0f87a02b0f8615460f4340250f3b215d0f2b8d980ed6b4fe0ed35d450e446f1e0e063e280d955a9e0d7835580c5b395d0c4437b60c1b28770b151d990a7be7f80a7363370a70bd7609ca2f7909b2bea70994c971096dfb2009663fd90940866e08fd207308d0953808950e490888f35c083cc77407d18ae707bee33d07a353d407644e8506fe1d6a06f1626506e1bf7806c7cf5b0651032d062f2ed105c8ad3205ae6512058fe465057a98070514dc930497bb070476169b0443f3b4039f3806038afbb302bad5ea025a0a1d022e5955021eb04c0215b14e016b64d5012b0094011c8ab9008d27380072984b007238fe
  | 6, 1 => 0x1fb93f411f2272eb1f1fcd2a1f0680d01ef97c851eb9f6d91e793f2d1e429d8a1e38bf1c1dec404e1d9e6b271d87ec931d6ff3df1d5b1b9c1d43eef41d194e0d1cd0dba81c2954491bdec92c1b92a1851b57ddef1b24eacc1b13190a1ad6e5091ad010b41a83b5891a62c46919ed20b919ec0d2519dc7b7719a8f8c5194aeba6191574eb18dd5d5318d366411872219a186c98ff1850f8ab184a1d881825e25d18227aa917d7dc9a17d08f5317aaf054175a8aad161ae4d915da11fe15891699151821a914ef6d5d14668ff11445b0d613f7b2011338749f130e81c812e1a01512bc9806121a8d4711958b271185a929118233c8114ca4e110dac4071075e0b5
  | 6, 2 => 0x321c70ae320a2b50320949be32033efc31fe52123169bfa1314e8a37314741ec312baa3831238202312012ef309be8f430378bb43024ab742fbbb27b2fb96ee72f8deeaf2f6b69242f4c32852f32e9c42ecb2d4e2ec30dde2da9f9062a941d432a935ef92a4617db2a17a0932a1704bd29aca5c428a5170a289684432850f5f52800360327db42b2274709eb27396d182705a30e26b08fac26a0d28e269ce539260ba99e25ef70e42565c5342551ed8625013f4b24612344238fdf00231d206c22ca52e522c95e0622c0747722761c7f2273f5a9226b11fd220dad7421ceb0d721c9a7e92168edd520ca382b20b109a420976a3f205ba72a204542d91fca5597
  | 6, 3 => 0x447f29e6441f0b1543c6ad2c43ae911b438880b242cbf8c842afbb0742818b6f4277320a41c612a04131d54f3fd3aa483fbbd1853fb0a4863f6310d93f3c34dc3ef7cd9c3ec1ed203e616fd03d3515303c9017963c8942cf3c61a04e3bed797b3bd74db13ba6b5dd3ba04c273b5f7c263b133f053aa47c063a79f63a3a52357b3a4cd64f39d79fc639c54d58395285c738f6a34138821eb7385dc4b538355f58381912ca37afc4ef37aa793e37796299375de221371896cc3713b6e036c1927036bc1c9236b14d6736ad7751363b135035dd5a6735c9894e35b20ca435807641351b791d34431d5d3421f46e33ada9fd339af1633365ad37331424d13258a176
  | 6, 4 => 0x5350b3895329f93752b71c1a52b15e9c529ced27529ada145246794251f7693751b99edb51aaea69519e134451356abd510f251d4fe7fe644fb500334f6881654ef7528f4ee66cbe4eabad684e9873ac4e15e30c4e11a79c4df0b5984dea04bd4da595604da4384e4cf47dc54c6978f64c437d8d4c0f4d134ba6bac14b2ed99b4b13b3664b0a01de4b03e5874ae53c1e4ad971884a9409a14a6f9d344a6377094a5cd46b4a36c66a48d60bdc489628e5486acf4f4829ebc54810379347e85348472985db46ea479546a0b1c8469dec6a468fafd946824c83465417d64625a08e45c70ab445bb828f4576a3ab451271ae44ed9d2244e3fa6644bf25da44977b98
  | 6, 5 => 0x645362bc6449844e641b4c9463fd058063edc54f632fc626630dec1a630cc18962657a41623a197b62207a166213571e618f9636615264346141524a6122f77c6070ebc7606c85b3605fe2c7605ba757602c6098602132595f97a8ef5f7f8cde5f3bcd5b5ee42b735e5b0f6c5df55e6a5dae100b5d5510f25d44922b5cb99cef5c4e24c35b5de0ff5b3f2d405a8973355a78b04459cef36959138e38585a206b584cc1dd58110a6f5805824a57a84974578813f15787eab557802f6e5775d2af573913f75662315b5601bdda55f76a2255d2806d55bdcd8d55bb59ff551a2cc854d13b43549ffd015488e246545752d9541756e553f579935365f53b535a8c1f
  | 6, 6 => 0x72b18b88729c8364727e0865726aee16723fd76f723743d572055ae071fd9fc371f3a1df71e14195716e3ff17147cf7e70bc8c2e708de53e70233bc1701b807a6ff80fc66f97f6336f5181c96f3882e96edf22116eb67e6f6ea190fe6dfabc486df6530a6dec07e46db822146d9e18a06d91828a6cf46a376cd5bcd46cb0e8486cadaa6b6c7a27b96c1c6ed06c062fe36be9f7296bc5f66f6bbf8aaa6b2d61ab6b2423ae6b12047d6af061096ab3dcc86a696f6f6a538e0069da05cc69d0590d6941f3676814795067f1849267d2b18067d0f2636749d41467341cf7672bd9436718a58466dafd5d6676a01d663472cc65b2cf096595a3c7654df7186467c4b1
  | 6, 7 => 0x8454f77584319e29842b415083ddfb2383c2805583b83fac83b633678389a82c831acfd782fcd50682ed4aff82ce74ac82582df8821bf4bb821294d181943cd2818c9f24816e44d58142f9f080e841c580db3d7a7ff8ee6f7fed664a7fa161f07f62b4217ec27f947dba646d7d57e1a37d31d4147d295bfe7d0201e17ccec4427ca7fd967bac92e97b6395e07adafec67ad164f77a2c0b2f79edb54079be6f2f796a4a1e78d3ec4478c09fd8777adbbc773930c1773843f97735beb9770e328a76dbe08576d82f2c7689d41576654c4f75f061fe75d546d075cd8f66754522c0750b2ff774af79fc74a7ba3274420e79744088b373f731137372dd2a733eeb3b
  | 6, 8 => 0x948a2d3194246b8d93ed2474934bd77f9346102492d22304924eedca9238cf42921230b391a6429390806266900b45318fbdd8338f6da0f98f2822fb8ef9abb38ead2ce58e3be9d98e083f988dad959b8d5bdcf28d4b252e8d039da88cea40e08ca8ceba8c9311b58c7a51d08c46a0a08c450a768c322c8f8bd7cfe68b23584a8a877a3289f7fbc789c84e818992c164898fc7f2895e89b08929364a8925e04088d3d3d0889245b98864773b8851a5358847c6c788438b5787ffd5a087dd27ad87aeb06587095b37868500fe867ce0f08667cf9c862489c3861ebc8f861c3e1885ab2acb8536bb218530933784df39cb84d713b184a180ef848143908457dd74
  | 6, 9 => 0xa3ae2370a39daec0a3332d5aa2f61766a2ca6221a2b948f7a25ca54fa207d7eea2001cdfa1da96b2a1704155a16c3686a139b385a0f4ebbfa0a883d8a0523f53a02712c2a01dd2159fbc9ef99faef6e69e723cc89e5c61f79e54a6b09e4d304f9e25bdfa9e21cfa19e17d6a49db90ea69d8270fa9d6d58059d6538959d52e1579c975dfc9c87c3cb9c41fb829c12830c9be412859b67e9f39b4ff8989abbc7df9ab9823c9a83688b9a57536e9a1089eb99abb96b99607b8098cc7d4398c223ce98aced7a98aa4ed798a4096e989ec6b2987f61ab97dff3c697b7a72297a4b185975c5d2a969ef730967b9de4960f470395510287953b45e19533d9e394a633ad
  | 6, 10 => 0xb3b7988ab3b63641b3a247bcb396f60cb37bc1bdb365093eb31eb997b3172bb2b2daa725b2bbf311b2a4c6aab216f515b20cfc4fb1ef0574b1752f86b1668a45b10dc440b091542eb06b1f98b044f903af76c5faaf170be7aedd53e3ae762717ad99f853ad97e301ad675019ad5aa229ad55f269ad4ada1aac8e6261ac692790aba023acab4cbc39ab27e7adaa01a6dda94c0af5a908725fa8d2eccea84b4d93a7e86e84a7bae2b5a75864a0a7428cbfa6f535a7a6a73267a6a429b9a67f552da6670bf8a638fe15a637242fa5f7f6b0a5eaf852a5909632a58480ffa558d593a4e60e66a4c4559aa4c2fa4ba49f9f11a45f851aa44d6ddca4220cd4a4157a03
  | 6, 11 => 0xc34da513c2a02c0dc252acbcc216282fc209b1ddc200642cc1d63109c1c0c5b5c1626cb3c159c4bcc1557cc2c0ed1acdc0ebc3f8c0e09d33c02b3da5bed81e09beaf04acbe960f5fbe90b99ebe86db30be78a512be6381e4be56136bbe10698bbda4b1c1bd3900e2bd3044febceca5b7bca2d123bc977e38bc865b24bc5dd0f8bbf5bbecbb695a21badacac7ba69b77aba4c0f55b9f547d0b9e8d267b9a58537b97a8c38b959e440b8e1de6fb8974261b8602b0ab7ffbc90b7f046b8b7625c80b7453f1eb6fe90b7b62cd184b61dc206b61a46d1b5eef771b595799bb548be64b5401721b505e943b5029f87b4b25630b407183cb3fe7b55b3ca1911b3c8e746
  | 6, 12 => 0xd50253d8d4fbed3fd4ed23afd4b91116d4af6e71d4683e24d3df60b8d3cbb645d3ac6c6ed313335fd2ec826cd2753d60d24126e5d1e98addd198912bd0c2a4cdd0b7e329d0b24dfcd033d695cff923f1cf785167cf769866cf6cc942cf4d643bcf4cbd80cf3e51facf36a572cf15e01dceecd0dece1f082fce139f13ce04df4bcd8a7836cbd69ce5cbce52bccb716e96cab24621ca4432e0ca0a5fb5c9efbbeec96d1838c89413d9c861c2d5c83a2353c823c974c7eccc91c76a2f79c6fc9081c6d5c3bfc6d0bd62c68ce149c6487b10c63a11c1c609b3a1c5d27ceac568528ec5553c05c51a87f8c4f818f7c4c485b8c42c2da8c40dafefc3f51813c376940b
  | 6, 13 => 0xe39be092e369e45ce3657bc8e363a689e2cd8c44e2a11c56e29bfdfee28a0557e1ed2febe1e36640e1b50941e160bdcae0eb83bbe05994fae030e0aedf1ea0d6def4de06debb1409dea6d843de9890adde5a7b44de403ddfde069c6dddc6ff0eddba4142dd6d225cdcdb3feadcc71c7adc8e329bdc8a8f24db6374addb2598a7daf78ac4dac9137cdaa98501da84b376da7c94aeda672925da36cc4cd9f4e04fd9b42f34d98a0933d98186fad9562ff2d947b179d8faa5b2d8b9a8a9d8a89942d897a095d8055ab5d7c729bfd7b8ff8ad7942afed785ab07d78115e9d75bfec9d714e24cd5f84034d5be79f3d581dc53d57680fad52a6487d522a940d5199fce
  | 6, 14 => 0xf3926946f378154bf36d915bf299ab09f27f50e7f27ae069f1f243b5f1ec306ef14d1ceff0f26d41f09360d7f08a3d9af06b10baf027e6d0effac9d4eff96f88ef20f2d8eee3b200ee82b5e5ee3918e7ee305f10ede7dc79ed54e805eccc5cccec20e92fec16c0f4ec0bab7cebe1d0e5ead51accea704a4cea61407be9bee8a2e9a8a9b5e96edfb8e95aa3f2e943f28ce8eb3cb1e8bd0804e8ba681ce88e90bce82395ede79933d4e7810687e6d06897e6995140e669cdb8e6506356e6135f1ee5734da4e5681f65e547c4e6e533197ee4cc6e5be4a13d3be456e83ce448df6ee44287ece43552a9e418dcaae406db61e3f88b04e3f4c537e3f455c6e3a1fc78
  | 6, 15 => 0xffe5ed26ff936099ff919c87ff72f83bfed32842fe57c431fe2be0fafda65df3fd4b9ea1fd4a93d3fd3fc563fced1cbdfc2d179dfc084311fbd7d172fbbf1137fb94506efb0707bffad89077fa8eae6ffa8087a7fa1139a2f923c680f90c97b2f8eb6c57f8c925a4f8aa88cdf85d5ed9f826bdbbf826b63ef8092260f7f87894f78ba577f76ae49df71e8972f6de9ce3f6d4b4def6d1ce3bf67f5264f650db1cf5f2c7b9f5d4d24af5878b2cf5626d86f54eb6f4f51a4ecaf4ee1915f44f7aa9f4417049f4070372f3d7f39ff3aabd85
  | 7, 0 => 0x30e710b830ce91d32f41e4922e6961b52db05b7e2d532f8b2d2846762c46dc782b6daaad29ce8d8626e19bf925ef70e423f7e92423a286aa23941d5b22c25e2821de4b08209ca4e02037d4601facb8561f8672b61f7033c91e8492181d26e0d219fcdcbd19e066be19ba1ec416cbddfb167dd83815aafbc614f99a1c14bc681a12ef853512a2c9fe117b9b0a11722359115886ef10bf14d80f7bb9480f49110e0f37dd2f0e7023560d8eb3d30d8a78630d2f80320b101f820af1ee9b0aea33540ab4adc309e86dfb06a6168f06779f470641460f062b20790612cec7058fe46505427a1e053fdb7b053453560514ee4f0352024a0301517902a51099008b727d
  | 7, 1 => 0x6779fa3d67243b136631b1d66580f8fb643bcb126400714163675adf626ee82d60e5074d60d0de4360310612600da1ef5e850c2e5af420615ac8c95f5a7d691d5a60222458b675d35861135958329c11573077e95623313e5580c955542ec0785365f53b532edde45224739150ec74e04ff9332d4f36a8fa4ded6c714d81105f4b8a6aaa4b5bf3624b50a0ad4b3c64e74b0f74944a9c2911497af4c94970cc8e494c888f4942554647fb747d462662154617139e45e89c56457da187449ae75943cdc83c43aa6ef03fa8c0033c188d413adc66a7399bc38337639d4836e414cd3654b14c3602a4dc35d42d9435ad773a3587aec631b0149c315a125c312b9b14
  | 7, 2 => 0xa6c6be5fa58c2fe5a50cf6aaa4f920a9a3ae2370a37fac28a0d98e919fa9b1759db90ea69da04c4f9adb565a9a3f85aa994ca46b9929642998fa57c198e7d3eb97945ce796ac9161964cb5f7958f6af2935188d792ce85cf8fb2ad1089f567b689bd03a7887ea62e87ed6a9387659d5886e3004085ab018f82abf92080db3d7a80245e7f801a80117fe9b84c7fce01437fa40e6c7f3856a27ec1478a7e0b153e7df175d97cb1d1a97c65767e7c1ba1ea7ad9fbc27ab527367a2ae7427946e4da752a9aed73774c1c735d5bff7257a1aa71d89de47167d63b6eef96c16dfce96c6ce0611a6ce020e06c7b909a6bca2ef0697534116837ce9a67cd6ed167cac910
  | 7, 3 => 0xdcbcbfbbdc175a6adb4c0b13da8bdfaeda270f2ed975ad84d8bda17ad7c2ee4fd4683e24d3df60b8d3ae3228d2e049c2d2098596d1e789e0d182b960d0d157b6d08351f3cfd813ffcf99e309cf73437fcde7f0d8c90d9a38c8a932b8c70e3ce8c5acfdc7c532dce7c400a038c2e989f0c066cd23bfeb6912bfbf85dbbe9b5de4bdcaf761bdc0bc7ebda4b1c1bd52b618ba9e9dc5b9f2cb64b98a0a69b83c4765b7e37ecfb79f8e82b7009315b587319eb56b9880b5005bf3b4931f91b37fd439b3515cf1b317d927b2f0e612b1c4b535b0b497b9b0165ac6af85f943aee8949fad1c22b5ac515e29ab028499aaf6fc74a8640d78a835d8cba8076183a7a8cba9
  | 7, 4 => 0xff34a24cfd811e5cfd31b98dfc4d7feafbc9b57dfb710033fb1f86a4fa8c0fccf9f16996f93e1e1ff9289e59f8333900f75d2e2ff72122fdf71d06d6f6af1dfeefb05c7bee03d179ed1d4acbeb07a135ea5d9077e9fccae0e9bee8a2e990715ae69c076fe68341e4e5543860e4de95fbe412e5d9e1daaf64df321008df139509df0398c0de30f886
  | 8, 0 => 0xe9475e4dddfd62dfd975ad84d0d157b6cec1e1d5cb56f506bcaa8a54b610816d983672418e289d6d8151f4be7f3856a27bde9db26bca2ef067219c703c6da0a33c08d0233b576e791f8672b614f99a1c058fe46505616d1d
  | 9, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xeeee00001111ff000000ff00fcfc00000303eeee0000eeeefcfc0000fcfc00000000eeeefcfc0000fefeeeee0000ee00
  | 0, 1 => 0xffff0000ff00f0f00000fefef0f00000fafacccc0000ccccffff0000555500000000aaaaf0f00000f0f0cccc0000eeee
  | 0, 2 => 0xfefe000000000000000000ffffff000000000055000000ffffff0000fcfcfcfc00000000111100001111ffff00001111
  | 0, 3 => 0xaaaa0000aaaa333300001111ffff0000ff11aaaa0000a0a0fcfc00001010ffee0000ff00eeee00000000030300000303
  | 0, 4 => 0xffff0000ee00cccc0000ffffeeee0000cccc55550000555500ff000000fffe000000fe00ff110000ff110003000000ff
  | 0, 5 => 0xeeffff0000fffcfcfc0000fc00ecec0000ecec010100000101ee000000ee0000ee000000eeaaaa00000000
  | 0, 6 => 0xffffffff0000eeeefefe0000fefeffff0000f0f0ff000000ff111111000011ffcfcf0000cccceeaa0000ee00
  | 0, 7 => 0xffff00000003fefe0000f0f0ffff0000aaaa000000001111ff030000ff00ffff0000ffeeffaa0000ffaaff000000ee00
  | 0, 8 => 0xfffc00000000ff00fafa0000f0f0aaaa000055550f0f00000f0f00000000ee00ffee000000000011000000ff
  | 0, 9 => 0xadad0000adad030300000000eeee0000ececffaa0000ff00a9a90000a9a9fafa0000fafa11110000ffff000000000303
  | 0, 10 => 0xfcfcffff0000ffaafcfc0000dcdceeee0000e0e0eeec0000ee00cccc0000ee000f0f000005050000000011ff
  | 0, 11 => 0xfefe0000fe00fefc0000ee00ffee0000ffeeaaaa0000a8a8fefe0000fcfc11110000000000000000fefe000000000f0f
  | 0, 12 => 0xf0f00000ff00ffff0000fff0ffff000000ee00ff000000eeffff0000ececcccc0000cfcfff010000ff0100fe000000fe
  | 0, 13 => 0xffee55550000aaaaffff0000a8a8ff110000ff00333300003333ffff00000101fffc00000000aaaa0000aa55
  | 0, 14 => 0xf0f00000fffff0f000005050ffff0000cccc001100000011dddd0000ddddcccc0000ccfffffc0000ff00ffff00000011
  | 0, 15 => 0xcc000000ff00fffc0000fffcaaa00000aaa000cc000000ff55550000ffffdddd0000ccccf0f00000f0ffcccc0000ccee
  | 1, 0 => 0xffff00005500eeee0000eeccdddd00000000fefe0000aaaaf0f000001010ffaa00000000ff550000ff55cc000000ee00
  | 1, 1 => 0xffec0000ffeca8a80000a8a8aaaa0000aa0000aa000000ff000000003333cdcd0000cdcdfdfd0000fdfd000000005555
  | 1, 2 => 0xaaaa0000aaff0000000000aa020200000202f5f50000f5f5545400005454aaaa000000ff555500000000050500000f0f
  | 1, 3 => 0xeeec0000eeec005500000055ff550000ff0005050000050500000000fafaf1f10000f1f1fafa00000000eee00000eee0
  | 1, 4 => 0xfffe0000fffefefe0000eeeeaaa80000aaa8ffff0000fefe00f0000000ffaaaa00008888fff00000fff0000f0000000f
  | 1, 5 => 0xaa000000ff00ffff000000aaaaaa0000ffffffa80000ffa8fffa0000fffacece0000cece000300000003cccc00004444
  | 1, 6 => 0xffff00000505f0f00000f0fafff00000000000000000005555550000ff00ffff0000fafafafa0000f8f8555500005500
  | 1, 7 => 0xffee0000ffccffff0000ffccfffa0000fff0ff000000fffffffa0000ff00fffa0000f0f0fcfc000054540005000000ff
  | 1, 8 => 0x33555500004444fafa0000faf0000000000505ff000000ff0f55550000505000000000000fffcc0000ffcc
  | 1, 9 => 0xff050000ff05ffff0000fffaff000000ffaa00000000fff0fafa0000fa00555000005550f5f50000f0f000000000ffaa
  | 1, 10 => 0xaaaa0000afaff0000000ff00000500000005
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1002
  | 3, 0, 0 => 0x10030030f010430e000c30d000c30b0300303000a30900083060307306050430300023
  | 4, 0, 0 => 0x15220418415210304415030420410061b1140f091f1e41d15031140f03041c410061118415061b1141a04191840f0e040c40617031141503111641503041440f0d040c4130612114
  | 4, 0, 1 => 0x1503042f41503112942e152d04415062c2b41503001141303001f4102103044192a1f1840304192940304001942703042842709042641d10031140f0325244030423024172203044
  | 4, 0, 2 => 0x3a15030041327030441539030043803043743603192a43503192a40f010c1f40f3403114061704184153303044150418164100603114151a0311415031f3240f311f184150304304
  | 4, 0, 3 => 0x151a041843f06030441503041640f251f1840f03281142703191f409000c0a40f09261140f10030440f3e030441504182941504001843d15030040603193c409081f164153b04184
  | 4, 0, 4 => 0xf0345044060c44434150304004032a113740b09000c40603110241d10030443603192340f340418410061b0440304024240601043741d1503044410603114100604184030419404
  | 4, 0, 5 => 0x15034a00438030419434030416406352c374410604184090c442340f03040241a3e0304403042a4940f042818410060304403251f1640612044840f1303114060304474150311464
  | 4, 0, 6 => 0x3044923403042816409042616403001f3740f130418415060c4f40f04184e40f034d1f4150418464154c0311415060c4b4042a1837415380311415352c234031123374060418024
  | 4, 0, 7 => 0x15065511415380418409040026404182337403192a1140f03045441503045341009000c4341a030440908521f40f0c2451406030402415030450406050c1f4150304404340304004
  | 4, 0, 8 => 0xf03045c43606191840f5b030441006035a4060304594061204584130304164210311374030446574100603194270304374561503004100655114154c041840f03081f4030400284
  | 4, 0, 9 => 0x1503043240603491141535222c40f0304484155e030443412042a409000c024150300244155d03004152a111841303040040d0c1f16404192a1840f0e0c1f40319112343d03192a4
  | 4, 0, 10 => 0xf03621f40419182341561030440635172c41a5b030440611183740f0c1f5141503046040f0904084155f030440f15352c40f0311374150601044030446024131a030440300191f4
  | 4, 0, 11 => 0x15001f184030437424670c1f58406044918421031911466152d0442715031142103043742703041946515030443412042341503046441511182340f630304410065504410032a114
  | 4, 0, 12 => 0xf0d1f6b46a06030441503001f436150300415350300469060311415090c6842203043741003112340601040241703042a41312042a40609070c40f081f434034a192a40f0418374
  | 4, 0, 13 => 0xf03044d43406121140f342d0441703042340f09241e40619111841003042a4131204234032a1f4940304371640f09046240f03191141521111840f01081f42715041840f0304584
  | 4, 0, 14 => 0x3403001f40f1511184060319114060c6e4340f04191841021031140311374640304293741521031140304003740f6d030443803191f4210304194690604184363803194156c03114
  | 4, 0, 15 => 0x3001f2841521041841571031140f03541f41503531f403042a0241522031140f042643422030419403192a2440f03040a40609446b47006030441003042341a03191140603046f4
  | 4, 1, 0 => 0xf100311406030c4440304191643427030440f0b030440f132d044041837464
  | 5, 0, 0 => 0x15060345045090c1f230251722090c1f5150676246b5150309001f50f7509721f5150603047451521090c1f515090c1f2050f45090c245000604191846906030c24515090c2429515092a73115060c1f513751503721f165
  | 5, 0, 1 => 0x9040c460251021090c1f509190c1f2950034061204434790c1f1650900190c1f577090c1f1651509040c3251509781f1650f030904375090c1f1c165091f6b371650f770c1f5850015061118406090c491153d06190c435
  | 5, 0, 2 => 0x1521030441503041f295090c1f7b16515060428185150304001f5150673114353d0c28432350f090c1137515090c1f2f515060304005131506031150609081f0257509721f1651506097a11522030c1f37513060304195
  | 5, 0, 3 => 0xf0b030c245150603040251521040c43509246b374657e06030419539060304375000304374640f030c1f5851509040c6056a06030c1f51509730c16506090418375150603047d5155f09040c50f0603251f515090c1f7c5
  | 5, 0, 4 => 0x1503120423534090c24165154c0c1f4353d060304375156109040c53d060c281851506032c245065b0304195040c4337465151a06030451503042a3751533090c1f53d09190c2350c7f1f4337515090418235157e0603115
  | 5, 0, 5 => 0x82090c1f1650f340603045158106030451509040c64527150309045030c1f37165090c801f375000f150418410092a0c1150f09620c1f5150603721f506081f4337506097311375100603041f5750c1f43165151a03041f5
  | 5, 0, 6 => 0xf0c2443375152103091151506098511538090c1f3752109040c37515068403045270904190c5651509040c53d060c7b4351509731123513120c1f235100683040c50f3403041f50603192c1f5001a03041943d150304235
  | 5, 0, 7 => 0x30c243746509040c374250f150904725150604184e510060c11435060c28438851506034d1f52109190c1150f342d0c1f517030c1f2351a04190c4352715090c1150f87090c2450f1503861f5001006031140f131503045
  | 5, 0, 8 => 0x15090c248c50603091911515210304115090c2824165131506041850f157e030450003192a1f40f10090c1f50f3e090c1f50015710304469060c1f185152a0c244350f090c248b5000f09081f4150609048a515068909115
  | 5, 0, 9 => 0xf150c241850f03041f2850601081f37515090472165192a0c1f4350f1f286b4350f0603042850f060904265158f0603045150635048e54a09192a0c5060d1f6b3750f6d030c1f51539098d6b509081f233750f091f6b0a5
  | 5, 0, 10 => 0x90c1f02425150603048850f15032c1f5092a0c243751d15090c1f506030419115157e06041851709042a0c515060c2451509190c1f4051503042337515034a042a5690603090450f3409730c53f06090c1f506090c24025
  | 5, 0, 11 => 0x361509000c515040c431651522030c2450b060c91435153509000c5000617030441d10090c1f5150603045451509246b165410603041f50f090c1f905001503041642209040c37510090c11235090c282388500130612044
  | 5, 0, 12 => 0x3042a1f375150603861f515091f6b1451539030c8d50f09040c5850f030c1f0a5150603081f51571030c2450f0309041950f13090c2450603041f0256a0609040c51506940c9351509000c1f515090c1f9250f0b091f6b5
  | 5, 0, 13 => 0x609041918509040c3716545090c1f16515210973115150609047250f090c1f9251506041895506090c1f4750f1503048d50f09190c11515060394045151f6b434650f260c1f4352e0f1503045150604734350f150309115
  | 5, 0, 14 => 0x6350c8e3750f1503041150f1303041f5150609111851306120c245190c1f432350f15032d04539060304195092a0c1f4950015030429406034a04375001503040041006090c1f50f13060304515090c979650f091f1c6b5
  | 5, 0, 15 => 0xf090c1f0250c1f1837465150304192a51009042a0c515065b030451504000c43515060312115090c1f92165060904260251a3e090c1f51506039a11515390603115000f03251f415030c2416599090c1f16515060304985
  | 5, 1, 0 => 0x15030c1f1451521030904500151a030443d1506031150f250c1f4350f090c1f9b5060919731150f0b030c1f515350c8e23509042a263750f132d0c1f53d0603041951709040c2350617030c24515034a0423515040c43295
  | 5, 1, 1 => 0x1503042a2c5151a040c435030904374653809190c1f5210904190c50f3d0c2843515060e0c1f51503042a18575090c24165363809190c5060c1f4943534090c1f165150603045c5156c090c1151506041118500100603044
  | 5, 1, 2 => 0x3041f233750f0b0c244350f030c1f1c50f0c1f43375361538030451f6b4323375060426433751506030495509040c293751521090c1150f3409246b50904000c3751006090c285000f34030441006040c435060304370a5
  | 5, 1, 3 => 0x154c03041f51a0309041951722030c1f515220c1f1850f15390304515030c1f20515060c8e9c5154c1f6b435154c06030452e15060304506730c433750f1509041850006090c6e41021090c11515060304485090c1137465
  | 5, 1, 4 => 0x5634090c8d52e152d0c1f50609040c6f50f3d15030453409000c1f515090c1f8c5090c1f49235090c1f28165150603049e51006030911515730c43235159d09246b5150603048d50609190c1150c1f43371653a0f1503045
  | 5, 1, 5 => 0x904262337509192a0c245090c1f8b1650f09040c0a5150609040850f0928246b515390604185700609040c5000f0304284150304192351009040c235000f090426415090c1f4051a09190c1150f15097311515060311375
  | 5, 1, 6 => 0x9730c23375341a090c1f51522090c1150c2443374653d1506041850603042c37515060c1f515100603041150f040c2843515060304a050309192a1f50f34030c245220904190c506030418375060d040c375150603049f5
  | 5, 1, 7 => 0x6190c244356315060304506170c1f1851503042c235150603621f515091f6b1650f09540c1f500410603044150c1f18165a1060304375060e040c37509042a0c025150304182351503042a245360603191f527150c1f435
  | 5, 1, 8 => 0x6040c4302527090c1f3751506098e115150309041650003042a37415032a1f11515210904735090c1fa2165159d030c245000603040240304192a1f509000c1f2854106040c435150603042b506091f1e375090c1f92285
  | 5, 1, 9 => 0x15090c111653a15060304513090c1f16506034a041951509246b4651509040c1451506039a045042a0c43375060e0c1f0250f10090c115090c1f465750f030c282450904190c165153b0c1f185342709040c50f0b09040c5
  | 5, 1, 10 => 0x1503042a8e509190c2423515390c8d43506246b433750f0c1f430a51506081f4355615098d6b515060418375000f130304415040c4346506090c1f595150689031150617090c1151506034a1150f1503001f5090c1fa3375
  | 5, 1, 11 => 0x3f06030c1f50f09250c24509040c23025172209040c51503042423515030904005152109040c515246b43235100609731151d15090c115060304243750f09040c1c55d06030437515030c1f1650f5b090c1f50f45091f6b5
  | 5, 1, 12 => 0x304191f2350f190c1f4351509000c1151506352c1f5a415060304575090c1f165102109040c50904190c29506031f113750f0309251f5090400190c506010c1f3752709040c2851535220c8e51d10090c11515030904295
  | 5, 1, 13 => 0x15042a1f18509246b233750f090c24585151a03090450f15034a0450f090c1f48500030423374000f0d0c1f415031f11235150904300c51509040c2f515030c2446506090408025150c244316515090c112950f340c1f185
  | 5, 1, 14 => 0x34091f6b1650f03450c1f5150601081f515090c1f325150c1f43145040c43233755615030c8d50f13030c245150603045851506a6030450d0c1f233750f15350c8e515060d1f6b515060304a550f0b0c1f43510060309045
  | 5, 1, 15 => 0x15064a04185150603001f51506090462506092611375090c2437165153309040c515a70603045150603191150603041f4950603048e3751006090c115090c1f46025151a090c115154c09246b51538040c43500154c03044
  | 5, 2, 0 => 0xf0c1f2818506030437575155f090c1f55675090c8d5060304191850f1f6b433750f06030437506120c1f4853509192a0c51503048e23515060304a950f34090c1150635170c8e506030c1f4751506a824435154c040c435
  | 5, 2, 1 => 0x153503042a5a1060304195153909000c51506032c1153809040c37515210c1f435150609241e5150603115a5090c1f143751506031118515ab0603045060304192c515090c1f6050f03041f3751506aa1f1853609192a0c5
  | 5, 2, 2 => 0x6041f183753d1509000c50f0309042850f15730c4352715090c245091f286b165150603044d50609190c3c51561090c1f5030c2423375341503042a50f0c1f7b43500360603194361503042a515a106031153a1509000c5
  | 5, 2, 3 => 0x21090c1f3750f090c2811515041f182352709190c1f56515090c1f5150603043c51006830c1f5000304192a40f1009040c50f3e09040c51506890c935154c030c2456d15060304534030c1f1653606190c43515090c1f645
  | 5, 2, 4 => 0x150604191851503251f235090c1f374250904190c405150603aa1f5150c1f184650f150304185271503041f50f820c1f435152a0c114351506890304504192a0c435410603090451a190c1f4350015032a1141509040c165
  | 5, 2, 5 => 0x15ac06030453d060304285100609047351521031f11509040c02425151209042a51503042a2850f1503042c53d06286b4351509042a265560f1503045152106031151d1509040c54106090c115060309040250f0c1f184e5
  | 5, 2, 6 => 0x6090c444030c1f28165155d0603115060cad430a51d1009040c53609190c23509260c1f16506350304375159d0c244350f130c1f1850f15a103045090c1f7c375060304192450309042a3755d06030419515063512045
  | 5, 2, 7 => 0xf4509040c50603191f11534150304235150604264353615030423517092a0c1f5560f090c1c50f0c282443515350304235150603040a5092a0c113750603043702534060304375360603043753d4c0c2843506090c11025
  | 5, 2, 8 => 0x690603041f5060c1143375150c1f43165000304192343d09286b235150603541f5001506352c4000603113740c1faf433751506550c24522090c1f375ae090c1f16515090c1146515a106041850f1303090454c0c1f43375
  | 5, 2, 9 => 0x3d090c281650f155d03045150603049c51a3e09040c5150c1143235060304198e50f15246b43504190c432350015042a18409042a0c495090cad230a50c1f18233756a06090c1f5100609040c50015031123409250c1f165
  | 5, 2, 10 => 0xf0d090c1f50f0b090cb0515060d040c51512090423515030428235101506031150006030449415090426235131503042a5154c0c1f1851506038e1150b1506030450f09040c025063e03041950f1503042450908801f375
  | 5, 2, 11 => 0xf15031f11515060e040c50fb1090c1f506040c494350f150603115001503001f413030c1f1653409040c165150c24434650f0304191f50b090c241655615060304503090423375030c1f465750f060304195090c1f58165
  | 5, 2, 12 => 0x150603041c53d030c282351503192a1f51538090c11510092a0c1f515000c1f435090c11233750f09246b375154c030904506030c1f595000f03043741506042418506120c1f585154a09000c5380904190c5155d0604185
  | 5, 2, 13 => 0xf1503048e52109190c1f50f030c1f5c50006041837415061f11185150603252450f094d0c1f5154c090c1150604191f1850609286b8850f040c433750f5b030c1f51506091f1e517090c1f23556150c8d435150c1f43295
  | 5, 2, 14 => 0x3606030919515210603045130603043750603081f375090c1f29375340904000c50015041823409040c4923509040c281650fb2090c1c515090c1fa3509000c1f375660f150304510060c1f43515032a2c1f5151a0c1f435
  | 5, 2, 15 => 0xf1503041657e06030437506350304195030904192a51509040c5050f030c2437503041f3746500271503044131503042350c2443233751f6b43374650f030c1f4850f750c244351506311f185152103041f51509040c405
  | 5, 3, 0 => 0x9192a0c115361506031150f090c1fb350f0904540c50b0609916b50f15060418506090c1f6f5150635031153406030419506030c2888536060304195154c0c244352715040c435341a09040c51503092a11500152103114
  | 5, 3, 1 => 0x2209190c1f50f09080c1f5155f030c1f51506039f1f50904000c2851a0304191f515090c8db45060c24183757006090c1f51a06030419510090c1f23515210c114351506010c1f50f15041f18534150603115159d0c1f435
  | 5, 3, 2 => 0x60e0c1f375092a0c1f025100609190c52709040c3757e690603045561509000c515352203045150c241823506032c1f3751006031f115000603191141506830c1151503042a115b21506030450f0c1f2843515030c1f605
  | 5, 3, 3 => 0x157103041f56615060304541060c1f435006906030440f152d090450f150304005157106030450c1f284316521090c1137515032c1f2351561030c1f5060e040c0250f0c1f438b51006830c11506190c11435090c1f0a165
  | 5, 3, 4 => 0x60c1f430250f3415030450f361503045060309113750b06030c9151006090c5a50f15350304534120c1f2351506251f18515061209115150603281151506092611515090c241650609040c5951015060304515063e03045
  | 5, 3, 5 => 0x150603041650f1503721f53d09192a0c515b60c1f165130612041f5000f03041941509042a1850f0c1fa2435090c1f8c375150309112352a0c1f4337509190c1f16566152d0c1f503090419235b5090c1f1653427090c1f5
  | 5, 3, 6 => 0x60904083753415060418536150604185150312042a5000f1503114060304113751503041f16515090c1fb855d4106030450fb7090c1f51506038a1f50b090c1f16509190c112350635170304515063504185151f6b43165
  | 5, 3, 7 => 0x150304112351509000c245155d09000c53d1503042a515060c8e2b50f150c114350f34790c1f50fba090c1f51506b90c245060309044950f0b09246b5061703041f50f04190c4350f0c1f183750f091f6b585
  | 6, 0, 0 => 0x150603251f515ab0609040c60015bb090c1f50f09040c1f37615090c249123613150603041f6060c1f244337615a14c090c1f60f0609040c376001521090c1f50f0645090c1f677090c1f233761506030c8e246064a090c243761506091f1c6b6561506090c8d6
  | 6, 0, 1 => 0xb1506030c1f60f15030c1f2460f090c1f28166153509042a0c61506030c1f9c6a1060904190c6000f1509730c5150c1f244323615bc060c1f4360f1506030c2461506090c1f0261506090c115a60f0699090c1f6001506090c245000f090c1f7b5154a090c24236
  | 6, 0, 2 => 0x150309042a503090c1f23376157e0603041f615bd4c090c1f61512090c1f23615030c1f282361509260c1f236341509042a0c6660f15091f6b600360609190c5361509042a0c615a106090c116151a06090c1f615092a0c1f3761506250c1f4361506090c1f9b6
  | 6, 0, 3 => 0xf75090c1f24615060c1f2418634150609246b6150609040c3c60034150603045000c1f4323375000904192a0c50036150603045be0f090c1f286001a09190c1f50f7506090c246000f750c1f435000f34090c2453d15060c284360015063503045561506030c1f6
  | 6, 0, 4 => 0x60304194003d0609286b50f15091f6b16600154c0c1f4353406090c1f166361506040c4360b15060c244361506090c249361506030c1f1c6000f82090c1f5090c1f24233760015092a0c1150f1315090c1f60f45090c1f286154c03090c1f6000f030c1f375
  | 6, 0, 5 => 0x604190c4350006090cad0a500060c1f18375560f1509040c6152106090c1160f1579090c1f615810609246b6150603090424600159d090c245155d0603090461509250c1f236159d06090c1f60000150603114271509040c1f615bf06090c1f60f1539090c246
  | 6, 0, 6 => 0x3d15090c28236063509040c376660f15030c1f60f15a109040c60015060c11435060904190c2460f15030c1f8e65d060904190c60f060c1f433760f4a090c1f3763d0609040c2861521090c1f116003d4c090c2850f157e090c1f6001571090c1f51509042a0c286
  | 6, 0, 7 => 0x15060928246b6001506120904500150603042850609040c37026004c090c1f3751579090c1f16600150609042651306030c1f376340609040c376360609040c376000f090c2824506030904191f60f34090c1f28600150c1f18235b21506091f6b6155d06090c116
  | 6, 0, 8 => 0x1315030c1f2360609190c1f116341509040c236060d090c1f376361509040c236341506030c2460f06090c1f8b6154a092a0c1f600090c1faf3751506090c24a060006030904375153509040c23615090c1f23586150635030c246150609040c0a6150603091f116
  | 6, 0, 9 => 0x617090c1f5ab06090c1f376150609540c1f6003d06030c2857515090c1f1660f15030c1f16615c0090c1f1667e06030c1f3760006090c113750015090c1f165661506091f6b60015030904235a106090c24376660f75090c1f606090c1f281661506040c28436
  | 6, 0, 10 => 0xb21506030c1f60f155d09040c6150609040c9c60f75090c1f1660f154c090c1f62e0f15090c1f6000f15040c435158106030c2460015090c11235000f1509246b50f3415091f6b615060c1f9143600000f15030440f15060c1f186150603041f116000904190c235
  | 6, 0, 11 => 0xf150309041f60000150604184101506090c1161506030c28246000609040c4957e6906030c1f60015090c244653d064a090c286153522030c1f6560f150c1f4363415090c1f4660f150603090461506091f6b1660b150609040c6063e0904190c60f1509040c246
  | 6, 0, 12 => 0x390609190c1f6005615090c8d50015090c1f295157106030c1f60f1506090c1160f1334090c1f6001509000c1f50f1306090c1f60f0904190c1f656150609040c6150679090c1f60603090c243760f060904190c60f15090c1f9e63d060c1f284361509040c28236
  | 6, 0, 13 => 0x1509192a0c1f615065b090c1f6150645091f6b615090c1f9123615060c1f430a60015064a0c8e5000f09040c3751503090c2423615090c1f8d166661506030c1f6000f45090c1f500131506030450f15090c1f11600060c2443375006906030c1f50f152d090c1f6
  | 6, 0, 14 => 0xfa1090c1f376154c45090c1f6150c1f433746615060312041f6000f15030c24515390603041f60f3415030c1f6000f99090c1f5560f090c1f37615069409246b600150c24432350f15090c1fa061539061f6b436150609040c1c6150609041f1860f1535030c1f6
  | 6, 0, 15 => 0xf34c0090c1f61506190c1f436660f1509040c60f15090c1fc161506091f7d6b6063517030c1f61506350c1f1861506030c1f166150609731f11615060309251f63d150603041f600157e06030453d15061f6b436001006090c1f5150609250c24600151a090c1f5
  | 6, 1, 0 => 0x15060d0c1f50f15060c24436361538090c1f60f154a090c24615210609040c6060c1f284337600090c242337534090c1f233763906091f6b37600091f6b374650609080c1f376000f75090c2450015060c241850f3475090c1f63415060c1f1860f3675090c1f6
  | 6, 1, 1 => 0x154c090c245150c1f28432367506090c1f16634154c090c1f600271509040c52e1506090c1f63d06091f6b3760f15090c1fb46131506030c2460034090c1f1650b15060c1f4361506097a0c2460f150c1f244361506090c24586152109040c1f61506090c1f486
  | 6, 1, 2 => 0x3d15091f6b236003406120c1f5001521090c1150f1509040c1660f3406091f6b6158106091f6b6150603940c24600159d090c1f506350904190c60f03090c1f3765615060c1f43636150603090463a0f15090c1f6150603450c1f61506730c2443609040c1f37466
  | 6, 1, 3 => 0x1a060904190c615061f6b43376157e06030c24606090c1f9c3761506090c24c26563d06090c2860006030904195341506090c1161539090c1f166361506090c1160f06090c24376060cad1f43376000f0c1f43375150635090c11634060904190c636060904190c6
  | 6, 1, 4 => 0x15090c1f9c2363d15090c1f16606090c1f183760f34090c1f8d61506030c1f7d6090c1f28233763da106090c2861506099f0c1f61a0904190c1f6150603041f376001506030911515060c1f281860fc0090c1f28615ab06090c246000f090c1f2851509190c1f236
  | 6, 1, 5 => 0x150603090428615bf4c090c1f6004106090c1f515090c1f1823615060c1f7b43600090c1f2816515352209040c600152a0c1f435000f090c1f8b53906030c1f37600030c1f374655606090c1f3761006090c1f116000609190c1151509042a0c116b2150609040c6
  | 6, 1, 6 => 0x90cad1f233760006090c1f0250f3406030c1f6158106030c1f610150609040c615063e09040c666150609040c61506090c1fc161506090c1f2b6000f150c1f1850f150904000c615bc090c1f1660f06091f286b600150603041151503120c1f2363d06030c1f376
  | 6, 1, 7 => 0xf1315030c1f60f341509040c61506091f6b8860f361509040c6155d060c1f436150684030c1f600092a0c1f3751577090c1f23615091f6b233760f153509040c60f15090c1f5864a090c1f374661506090c281161506040c114363d15030c1f23615bb4a090c1f6
  | 6, 1, 8 => 0x15060c1f184e63a1506090c1f6560f15090c246003d060c28435064a09190c1f60f150c1f4316615069a090c1f6660f090c1f3761582060c1f436000f1503090450015091f6b1651506090c1fb461506030c2493669a106090c1f6000f090c1fa253d0603090c286
  | 6, 1, 9 => 0xf157e030c1f6001571030c1f5000f15090c1150609040c113761509040c1f16615090c1f16966000f13090c1f51581060c244365d410609040c60f15a1090c2461506098a0c1f606351709040c6150609040c1660f1509720c1f6000f0904190c515090c1f37166
  | 6, 1, 10 => 0xf06030c1f2860f3439090c1f60f0609260c1f600150609041851506350c1f8e6be0f150c1f4365d06090c1f376061709040c1f675060c1f433760f15ab090c1f63406090c243761506034a041f6c0060c1f433761506940c1f9c60f1375090c1f61315060c1f186
  | 6, 1, 11 => 0x150609040c74615060c282443675150c1f432360f15090c971f63415090c242360f15091f8d6b615c306090c1f60f090c1f37166001506031204515390609246b6150694091f6b600153906030451509720c1f1661509040c11236003d0609190c53d1509042a0c6
  | 6, 1, 12 => 0x64a091f6b376001306120c1f53d150609246b61506030c1f886003d1506030450f15c5090c1f6b23d06090c286153906040c436157e060c1f18615030c1f233761315060309046690603090c1f60f343d090c1f615064509040c61506090c1fc4615224a090c1f6
  | 6, 1, 13 => 0x1509040c1f296150904000c1f6154a091f6b236b206090c1f376000617030c1f515060904000c63d1506040c4360f1503090c246be0f090c1f37615090c971f1660015030c1f1650f15090c1fc76a41506090c1f61506090c24c660015060973115003d090c28235
  | 6, 1, 14 => 0x15c04c090c1f61506730c1f4360075090c1f165150609040c02600154c090c1f5390609040c3760009040c3746515064a09730c6b215090c1f23600090c7f1f375150609040c7d60f0609250c1f675090c1f23376000f150c24435157e06030904600152109040c5
  | 6, 1, 15 => 0xf34091f6b506091f6b370a6153906030c2460f15090c24b06561506090c246150603940c1f6151a0609040c61509042a0c37615060c1f431666606090c1f37615a706090c1f6154a090c1f1660f3d06090c2861506090c24186000609081f3752e0f15030c1f6
  | 6, 2, 0 => 0xf34090c1f376413906090c1f61506090c1fa96003d06090c7b50f34090c1f586150609720c1f60f06090c1f58615060304191f6100609040c1f6151a09040c1f615060c1f1895606174a090c1f6150603120c2463d0609040c3760f15030c1f8d615060d090c1f6
  | 6, 2, 1 => 0xbe15060c1f436150609246b3760f3409040c1f60f15032d0c1f6001a0904190c500150603043753d1509040c23606034a0c1f3763d1506030c24606090c1f375761506090c1fc260f1306030c1f60f340609040c615810609040c61506b1090c1f6000f090c24375
  | 6, 2, 2 => 0x3615092a0c1f61506090c971f61506091f8d6b615034a0c1f2361506040c43376150603041f1860f75090c1f8d61535092a0c1f615065b030c1f60f150c1f284360f1509860c1f6001006090c115a10609190c1f60006090c288850f1539091f6b6154c06091f6b6
  | 6, 2, 3 => 0x9192a0c1f506090c1f37c86000f091f286b51506090c1fc76660f15090c2461506030c1f5c63d0645090c2860f1539090c8d615a10603041f61506c5090c1f60f3d15091f6b61506094d0c1f61506091f6b9e6150603042c1f60015092a0c2453415092a0c1f6
  | 6, 2, 4 => 0x6260c1f4337639060c1f433761506030c1f956000c1f43374653615060c1f4360f0609040c2861506091f6ba0634bc06090c1f60645090c1f376000f34030c1f506030c1f370a6b21506090c1c61506090c1f3c6be06090c1f37603090c1f37466152109040c116
  | 6, 2, 5 => 0x1509040c23376154a09042a0c61506030c243760f15090c1f1861545090c1f23600150609048e5a106091f6b376155d06090c2461506030c1f4861506030904116001503042a1f57515060c2443615c0060c244360f09040c1f2860f4a99090c1f60f15090c1f9c6
  | 6, 2, 6 => 0x1599090c1f2365d0609190c1f6000b06090c9151506090c24b06343d06090c2860006190c1f43515042a0c1f436150609040c886363d06090c2860f1539030c1f60f15090c24166560f15090c1f6060904190c116154c06030c1f62e1506030c1f63d060c1f43376
  | 6, 2, 7 => 0x6090c24375001506350c8e53606090c1f37615064a09246b60f3d15030c1f600061709040c5001506034a0451506030c1f9e615060904540c63d150c1f432360635090c1f37615060924916b6410609040c1f61581060c1f436001509040c1651506030c1f8d6
  | 6, 2, 8 => 0x609040c1f026150603041f246000f030c1f2851535090c1f236155d0603041f6000f09260c1f5be0f15090c2460015060904735bc060c1f433767506090c2437615061f246b4361506c9090c246c006090c2437606090c1f370265615090c1f16615a10609730c6
  | 6, 2, 9 => 0x15069409040c60f753d090c1f63d15060c1f1861506030c1fa067515090c2423609042a0c1f37606030c1f18376150609860c1f609260c1f233763615090c1f236150609080c1f615a1090c1f166b21506090c24606090c1f379b60f7539090c1f61539060c1f186
  | 6, 2, 10 => 0x64a09040c3760f060c1f2843600150904000c50f4a090c1f28606091f246b376661506090c246000603041f3751539060309046a106030c1f3760009190c1f23500061f6b4337515030c1f182363d1538090c1f615060c1f438b63d090c1f233760f1509040c8d6
  | 6, 2, 11 => 0x153906090c1161506030c249160f15c00c1f436000f09250c1f50f15cb090c1f6001503041f2353d1506030904615060cad1f43606040c1f433761506090c24ca615060904980c60f1509040c1161506030c1f2b600151f6b4323539060904190c6001509040c295
  | 6, 2, 12 => 0x6090c1f49515060c1f43886001506730c4353d060904190c6150689030c2461503090c1f166154a09040c236150c1f43233761506034a0c246150904192a0c6063e09190c1f60f155d090c1f60f75150c1f43615091f246b23615069a090c1160f3415090c246
  | 6, 2, 13 => 0xb71506090c1f615090c1f24166001506030419500100609040c515060c1fa243600151a09040c51506090c241660f15090c1fb06150603041f8e600150c1f431650f0609190c1f6000f3d090c2853d1506090c116061703090c1f606090c1f37cc615040c1f43236
  | 6, 2, 14 => 0xf150603041f615060c1f18376000f13030c1f5000f3409040c51506091f6b5860609040c370a60fc0090c1f376000f0b090c245000f090c1f3750f15061f6b43615060904731160f154a091f6b600091f6b23375000609042637515090c1f238b6000f090c1f585
  | 6, 2, 15 => 0xf154a090c8d6cd06090c1f37615090cad1f23609040c1f233760015060304185560f34090c1f6001506760c24506030c1f2437600154c091f6b536153809040c6be1506090c24615ba06090c1f60fb215090c1f6000609730c3750b150609246b6150604190c436
  | 6, 3, 0 => 0x154c09040c1f60015a10603045150603090437615030c1f2423615090c1f238860f153909040c61506770c1f586001509730c235154c0609040c60f150c1f8d43615bd06090c1f61539060c2443600150603042c500090c1f37165154a090c1f466150645090c246
  | 6, 3, 1 => 0x150635090c246152106090c1f61506090c113761306090c1f3760f3d1509040c615ab06091f6b6a41506030c1f6150609040c9e63d15060c244360f0677090c1f60f34090c1f1c6150609040c8d6ce0f15090c1f60f06091f6b37615a10609246b63a0f1509040c6
  | 6, 3, 2 => 0x15cf06090c1f60f150609730c61506030c1fa561315090c1f2363906090c243766615090c1f16600090c2437465361506090c2461506cb090c1f634090c1f374660f15034a0c1f600001503042a400030c1f23375000f09040c285150904190c23615bb06090c1f6
  | 6, 3, 3 => 0x6030c1f8e376340609190c1f61506030c241860fa1090c1f286360609190c1f6003d06090c2850f15090c1f1667e06090c1f37600154c030c1f50015042a0c435063509190c1f60b1506030c246100609040c116150609040ca06560f090c1f2861506030c1f586
  | 6, 3, 4 => 0x1a0609190c1f60f75060c1f4360f3406090c2460f754a090c1f615064a0c1f186150309042a1f61506090c1fd06150609620c1f6060c1f43370a600410609040c515a706030c1f6a10609040c3761506090c1fb06000609190c2451509042a0c2463dc006090c286
  | 6, 3, 5 => 0x1506030424534150603041f600155d06030450904192a0c1f636150603041f61506c9090c1f60f06030c1f376150609040c2b615a106030c24615030c1f8e236001506246b4351506030c1fa960f34090c1f2464a090c1f2337615063503041f63d15090c24236
  | 6, 3, 6 => 0x1506040c244360f15390c1f436155d06040c4367e6906090c1f6153522090c1f6560f15091f6b6154c060c1f4360009042a0c375154c4a090c1f60f1545090c1f615060c244337615092a0c1f11615ab06030c1f60009d10c1f37506030c1f37576000609040c025
  | 6, 3, 7 => 0x60304374157106090c1f60f03090c1f2860f3d150c1f4363a150609040c615060c1f439e6001506031f115064a0904190c615069a09040c6159d06090c246be15090c1f1660f15a1091f6b615060c1f8d43600060304191f53d06091f286b615064a090c8d6
  | 6, 3, 8 => 0x101506090c1f615063e090c1f600060d0c1f3750fb234090c1f615064a090c116560f15090c8d60604190c1f436001539090c8d5006906090c1f5000609246b3751506090c248b63406091f6b376000f090c1f0a5ce1506090c1f600150609081f50f1509000c1f6
  | 6, 3, 9 => 0x609040c243760f39090c1f3765d0609040c3760f3615090c1f615061f286b436001509246b2354c06090c1f3763415091f6b23600001503042340006040c433750f1535090c1f6000f0c1f2843515060c1f114366d1506030c1f6090c1f23370a61506091f6b0a6
  | 6, 3, 10 => 0xf09190c1f50f15030c1f186000fb5090c1f500150603048e51509040c24236154c0c1f2843606090c1f9e37634150609730c60015040c4323515090c2423376060309041f376150689030c1f60f7515090c2460f15c0090c246150603041f286000f15090c245
  | 6, 3, 11 => 0x904190c1f236000f151f6b435000f150603045150635120c1f615ac06030c1f63d06030c1f286a4150609040c61506090c1f90606090c1f113761506090cd21f6150309041f236560f15030c1f65d4106090c1f60015090c24165063517090c1f63415090c1f166
  | 6, 3, 12 => 0x9040c233750f150c1f433760006030c243753406030c1f3760b1506091f6b615090c1f112360f15091f246b63d15092a0c1f606090c1fa03761506091f6b9c6000f1503041f515060c24914360635030c1f3760f150609246b6000f0b090c1f50f15a1030c1f6
  | 6, 3, 13 => 0x150c1f43465561506091f6b6b20699090c1f6560f75090c1f60f15040c1f4361535030c1f236150609040c5861506030c1f0a615091f286b2360f34090c1f16615060309041961506090c1f746131506090c2460f1506040c4360f154a09040c60015090c1f145
  | 6, 3, 14 => 0xf77090c1f5000f090c1f1c5000f091f6b37515a70609040c6001506041f185150609190c1160609040c1f496660f090c1f2860f75a1090c1f615a1060c1f18600150609a82450f1303090c1f600154c09040c50015030c242353415030c1f2361506260c1f436
  | 6, 3, 15 => 0x157e06090c246be0f34090c1f615090c1f28166150609000c1f6
  | 7, 0, 0 => 0x1506030c1f186003d06090c1f37600751506090c24634751506090c1f70015c006090c24636751506090c1f73415c006090c1f700001506090c245000609260c1f376003906090c1f3760000090c1f3746500361506090c1f600150635090c1f6001506090c1f7d615a10609040c1f715a106090c1f377
  | 7, 0, 1 => 0x15064a09040c60015060c1f4337600bc06090c1f37615064a090c1f9c7001506091f246b60000150603041f50015a106030c1f6000015061f6b435150603090c1f377003d15090c1f236000f3406090c1f600158106090c1f6b23d1506090c1f715aba106090c1f700000609190c1f5001509042a0c1f6
  | 7, 0, 2 => 0x15090c1f23376000f7515090c1f6000f15c0090c1f6001506090cad1f600000f15090c1f5000609040c1f376000015091f6b235000f06090c1f286000006091f6b375001506090c1f8b60f3d1506090c1f7150609040c1f247155d0609040c1f715c006090c1f287001506090c1f286001506040c1f436
  | 7, 0, 3 => 0x150694090c1f6000015030c1f2350f150609040c1f713751506090c1f715064a090c1f24700131506090c1f60f1506090c1f377000006030c1f3750015060904190c6000f1506091f6b6001506090c1fa26000015090c1f165001509040c1f236001506030c1f246001506090c1f8860000150609730c5
  | 7, 0, 4 => 0xf34090c1f50006090c1f370a600001509042a0c5000f1506030c1f600154a090c1f236b215064a090c1f70015a10609040c6001506030c1f8e600064a090c1f376003d1506090c246343d1506090c1f700157e06090c1f6363d1506090c1f7000f15090c1f8d600153906090c24634153906090c1f7
  | 7, 0, 5 => 0x150609040c24634150609040c1f7000f1539090c1f600155d0609040c636150609040c1f700154c06090c1f600001506040c435001506090c2437615063509040c1f7341506090c1f377341506090c1f5870f15064a090c1f70000150609246b500341506091f6b6000000150603044000f7506090c1f6
  | 7, 0, 6 => 0x15064a99090c1f700001509040c23500001506030c24500341506030c1f6001506090c1fa0600150635030c1f6001506091f286b600000609040c37500000f090c1f285001506090c1f11615a106090c1f24700060904190c1f6000f3d15090c1f6001506090c1f9e60015060309041f6001506090c1f8d6
  | 7, 0, 7 => 0x560f1506090c1f700150609260c1f66615a106090c1f7000f1509040c1f60015060c1f24436000f150609040c6000f15090c1f3760015064a090c246001506090c24916150603090c1f2471506354a090c1f700000f15091f6b5000677090c1f376150609040c1f28700a106090c1f37600154c090c1f286
  | 7, 0, 8 => 0x150609250c1f60015090c1f242360015bc06090c1f600000f15030c1f515064a090c1f2870000150c1f432350006090c1f24376001503090c1f236753d1506090c1f70000060c1f433753d15c006090c1f7003d1506090c1f6000603090c1f37675153906090c1f700150612090c1f6001506030c1f286
  | 7, 0, 9 => 0x131506030c1f60034150609040c615c006090c1f3770036150609040c6000b1506090c246001506090c1f3760f1506090c1f2470015063509040c6001506090c1f586000f15060c1f436000f154a090c1f60000090c1f2337500000f75090c1f5000015060c1f185003d1506090c2860f150603090c1f7
  | 7, 0, 10 => 0x3d153906090c1f7001506090c1f91615a106090c1f28700150603090c24615063503090c1f7660f1506090c1f700150609040c286341506090c1f1c70015ab06090c1f600157e06030c1f600001506090c115000f06090c1f3760015a106090c2460000060904190c50000150603090450000154c090c1f5
  | 7, 0, 11 => 0xb2341506090c1f7001506090c1f0a6be0f1506090c1f7150603090c1f287000006090c24375003406090c1f376000f15a1090c1f6003d06090c1f28600560f15090c1f60f1506090c1f167341506090c1f24700000f1509040c57515064a090c1f7150609040c1f117000015060c2443515c0064a090c1f7
  | 7, 0, 12 => 0xf341506090c1f70006090c1f2837600000f150c1f4353d150609040c1f700150609190c1f60015b506090c1f6000f1503090c1f666341506090c1f715390609040c1f7003d1506091f6b6153906090c1f3770015090c1f374660015060c1f28436000015090c24235003415090c1f23600153906091f6b6
  | 7, 0, 13 => 0x6090cad1f3767515a106090c1f700000f090c1f37513150603090c1f700150603120c1f600153906030c1f600561506090c1f600150609730c246001506090c1f1860015090c1f28236157ea106090c1f715ab3906090c1f7000b1506090c1f6000f15090c1f246001506090c1f9c6000f1506090c246
  | 7, 0, 14 => 0x155d06090c1f6007515060c1f43600341506090c2460015c0060c1f43600150609040c11600660f15090c1f63d15064a090c1f7001506090c1f7b6157e0603090c1f7150609040c1f3771539064a090c1f70f1506090c1f28700150677090c1f6001506090c1f1c6001506091f6b376003d1506030c1f6
  | 7, 0, 15 => 0xb21506090c1f615064a090c1f37700be0f15090c1f6007506090c1f37600c006090c1f376000006090c1f3750015064a091f6b600158106090c24600003d06090c285000f15090c1f16600158206090c1f6150645090c1f287001506030c1f376751506090c1f24715c006090c1f247001506090c1f246
  | 7, 1, 0 => 0x3d15a106090c1f7001506034a0c1f60f751506090c1f7563d1506090c1f700000f15090c245000f3415090c1f615ab064a090c1f7003d150609040c656153906090c1f700661506090c1f6001506090c1f8e60015390609040c6001506090c28246007515090c1f236341506090c1f28715064a09040c1f7
  | 7, 1, 1 => 0x15a106091f6b6155d3906090c1f73d150603090c1f70f1506090c1f8d700150694090c246001539060c1f43600150609040c37600150645090c1f6000f15090c1f286be751506090c1f713341506090c1f715390603090c1f700be1506090c1f615060904190c1f7001506090c1f16600150609730c1f6
  | 7, 1, 2 => 0x3d15060c1f43600150699090c1f6
  | 8, 0, 0 => 0x15a106090c1f600150609040c515064a090c1f6001506030c1f5150609040c1f61506090c1f376001506091f6b53d1506090c1f6153906090c1f6751506090c1f615c006090c1f6001506090c1f5000f15090c1f51506090c1f286001506090c245341506090c1f6
  | 8, 0, 1 => 0xf1506090c1f60015090c1f2350006090c1f3751506090c1f2460015060c1f435150603090c1f6
  | 9, 0, 0 => 0x1506090c1f5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 20
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 52
  | 9 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x34df0013f03c000cb200024d34bffbcb2dffd80003ffbcb2dfffcd348000
  | 0, 1 => 0xffff00032cb7fffcb2dff340003cf2ffff30d800033c9cb2dfc100003ffb
  | 0, 2 => 0xfff200000003ffffff200000c83fffffffffdb2c80000cb2d0013fffc004
  | 0, 3 => 0x34d2cf27fffc004ffff0010d34b300cb2d0013f37c00034d20000d348009
  | 0, 4 => 0xfff200000037fff34d2f3cb2cb4c3603f0fffff03c000ff2f00100343fff
  | 0, 5 => 0xffefffffff6cb2d00000003ff200000000d00800000d0ffecd348000
  | 0, 6 => 0xdffffffcbffbfffffffffffff04fc0f00132cb7fff34d2f3c8d348000
  | 0, 7 => 0xfff20027fffff04fff2cf240034004fcdf0003ffffffbfcdfcf27f008000
  | 0, 8 => 0xdffd80034000fffffc10d37cc3634d203ec0000000fcd200000c83fff
  | 0, 9 => 0xcfc8d34800034d2ffcbf37c0000000cf03fffffcdcb2dfffc0000009
  | 0, 10 => 0xdffdbffff3c9cb2df3d8d34bf0034020000000000034d200c80037fff
  | 0, 11 => 0xffff0003fc88000fcdfffecd34b3c0ffffffdb2c80000000dfffc00000fb
  | 0, 12 => 0xcb2d0003fffff04fff2ffec0fc3ffbfff2ffc80003cfbfc0f00000fc3fff
  | 0, 13 => 0xdffef2c833c9fff2cf03fcbc000ffff0c37ffc8000ff220000d348c36
  | 0, 14 => 0xcb2dffff2cb4c04fff2f3c80c80004cb2df3d80003fffff2f0003ffc8004
  | 0, 15 => 0xd0003fcbfff63402cc000003fffcb2dffff2c83cf2cb2dfffc0003ffb
  | 1, 0 => 0xffff0000d34bcf2cb200003ffcb3c9cb2d0013f348000ff2f30d80000000
  | 1, 1 => 0xfc0fffc800033c034d200000343fff000d0c340003cf2cb2dffd80034c36
  | 1, 2 => 0x34d2fffc00033c934d200272cb7f36cb2d30d8d34bfffcb20000000000fb
  | 1, 3 => 0x3402ffc80c80c36ff2f00000000032000dff372cb7f04fff20000d00bf00
  | 1, 4 => 0xffffffffffcbffb3402cf03fffffff0320fffcd34b0c0ff2ffc1003400fb
  | 1, 5 => 0x340f0003ffcb3c934dffffff03f3c0ffffff34d34bcfb00d000240000c32
  | 1, 6 => 0xfff200cb2cb7fcdff2200000000c36cb2d0003fffffcdffffff132cb4000
  | 1, 7 => 0xfcdff3cbffffcf2fffffc13f03ffffffff0003fffff04cb2d30d80003fff
  | 1, 8 => 0xc372c80c32fffffc100000032fc0f03ef2cb4c04000003eff03fcf2
  | 1, 9 => 0xfc0f00cbfffffcdfc0fcf240037f04ffff00032cb4c04cb2dfc1000373c9
  | 1, 10 => 0xd34b3fbc80d00000000032
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf3c1aa9ff03d558f3c3aabfcf3bff8f3ccffc00039558f3ceffe3cf3bff8
  | 0, 1 => 0xffffffe38e3bf58e38efd224923cf0fff9badc0019148e38cfc02493bdf8
  | 0, 2 => 0xf3c0aa800000007fff0aa8008c0827fffcffc3cf02aa00c31001fffc6aa7
  | 0, 3 => 0x71c6cf21b6c4207fffffffdc713380f3c0aa83ff3fff8f3c0aa8030cc00f
  | 0, 4 => 0xfffeffe2493fdfff3c8fbc238e4c3703f0aa9fc039558fc3f557c00c0007
  | 0, 5 => 0x3ffffff8f3ccffc3cf33ff00c31001fc03955803c0aa81c702280
  | 0, 6 => 0xf557ffffbff8f3ceffe3fff3fa0fc0f557c30c40079e78f3c3c73b7d8
  | 0, 7 => 0xfff0aa9fcf33fa0fff6efa00004007fc3f5563ffffff8fdcfdf63f039558
  | 0, 8 => 0xf5560003d558f3ccfe01c7266971c7303fc0039558ffc0aa8000c0007
  | 0, 9 => 0x7df5cfdc30c0000f3ccffc3f73f7d87df5cf1fcf3bfc80c3f557c000c00f
  | 0, 10 => 0xc5543ffffff8f3c8fbc3cf33fa0f3ceffe2493bdf81c7102dc0004007
  | 0, 11 => 0xf3ceffe3cf3bff8ffcfffe1c7133c0f3ccffc030c0000000e5560000c05f
  | 0, 12 => 0xe38ffd63ffffff8fff0aa800fc2aa0fffcffc2492fcfffc3f557c0f02aa0
  | 0, 13 => 0xf556238d9968fff4ef83f0fd5586db70c3fffc6aa7ffc0aa81c71b3cf
  | 0, 14 => 0xe38ffd7f8e22e00fff8fbc000c00079e79f3de4923cf7ffcfffe3ffc2aa7
  | 0, 15 => 0x900f5563ff3fff87186cd2009028a78e3f75fe79e3cf0e38cfc1e4923cf0
  | 1, 0 => 0xfff9bac3cf3bff89e70a283cf1bbe8e380a803f702280fe3f75fe4039558
  | 1, 1 => 0xffcfffe1c7133c071c6cf2007022870007043e79e7cf7fffdffdc0024417
  | 1, 2 => 0x71c6cf3c000000000020023bef7f37820830c1c7022878e30208030cc07f
  | 1, 3 => 0xf3ceffe008c0827fe3f75e030c4037000e5523bef7f07f3c0aa03ce3bf58
  | 1, 4 => 0xffcfffe3cf3bff871c6cf23fffbff80380a81dc7032c0ff8ffd6001c00a7
  | 1, 5 => 0x700f5563ffc2aa071cfdf7ff73f7d8ffcfff62492bcf80030001e4922cb0
  | 1, 6 => 0xfff1aadf8e33f00ff80a80000000078e3f75e3fffbfe8f3ccff0238e4c30
  | 1, 7 => 0xffcfffe3ffffff8ffcfff63f03d55fffcfff63ff33f80f3c8bac000c0027
  | 1, 8 => 0x1e38e0c30f3ceff200004017fc0f557e38e0c200000001ff93fdf8
  | 1, 9 => 0xfc3f55ffffffff8fc0f5560003d558f3ceff223824c10efbcfc80003d558
  | 1, 10 => 0x1c71f3dfe00f556000c0027
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 211 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 211 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 211 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 211 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 205
  | 5 => 1777
  | 6 => 2642
  | 7 => 467
  | 8 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x45bc63f3457da187452e6bbd40d3aa5f4071a9693fc4f33d3fb81f293e2efc193dadc5643ab1a3813933d6d738f3abb33675b21934bd442c338e750232266911320a2b5031828ae9307d51f02f7ff3ec2f4028db2dc97f5f29aca5c4291faf9326c402c426ac8bb4253cbdd623cf2bd32260b0e52224d65921dcc9a12084db851ffd10c21fa599e31d62db141c40c0551aaba4c0199a884418fce80c18f252a8175a8aad165e978e16556d4e151821a914ac562d13c5b174131d50bc125c37831194c972105bb59c0fa0cb150f5a86640eaf97c60d9ed5e40c7ebd920b5e61ee0b2385f70ad3c71b08f95b50080b54b4042c14ff025a3b1601995dbf0017d212
  | 4, 1 => 0x93aafad791df6260910eaf608fab40548c1950908b017088898e61d98859dde6872e158b86e04acb861774e285c734c98595e0fa848007f18474792c844b6af87d41ea6f7d0a1f777c37ca1d79698e0f7800f99077cff44d7784cc7575e5bdb874448bf07276c8d7713c4759700843c76f2ffbc56e69303f6ded80b66b5d19c86a276ca469ed9ff2694a26b16948df7a68359b8b6786c548676dd1ee6565604e652b92f0652a4fdc6188297a5f45c0765d8c28495d627b225a9bf0aa57aeae5855e3807454e09cf9549b33cb540ef94e53a117705323cb9e4fce56e64e5670e14a9040b94994648b496267ea4691304c4648ac3f46179c424613ac8946088b5e
  | 4, 2 => 0xeefd9ee4ee68bafaede1bd74edb71904ec9926d1ebf4fc2eea6a7515e92f63a9e88c24aae84d6297e82395ede780a6f5e74eb62ae649bba6e6422320e59049e0e48cfb24e39be092da4691a2d9f49a2dd7fa4d9ad79dd6e1d5224503d4a96334d3234656d297bf37cf15e01dce9b90fbcdef6b98ccba4546cc7e0f8fc550388fc38d689ac1ed6adec16b722cbf9a54f7bf0bc2e2bdbd291abd4aacf7bc9339d8bc7f5dacbc657c5dba159086b70d1f35b67cf4c0b56c82ddb50301c5b4cd7a8facebd891acadb127a9501d5aa8b675baa5f4fa92a59a7669a3097e89a1321be5a0f2c9439e4185389cc347299cbfe19d99f55bbc98db1b3a97d8870a9476d61c
  | 4, 3 => 0xffea67b6fe2b51a9fd4e57defb87a4aefa1821daf94725e6f8a8e8f3f76e907df5c9c004f4d73df8f369abf5f1d6c1fff100903a
  | 5, 0 => 0x96dfb20093708670930aabf08fee58c08f71dae08e9c98a08adaf7e0893a47c086b66f00869fa75086859a6084550dd07b6bec807a7516a077510870743e59d07048d5006f1626506ee41bb06e7938806c8f7de0677d975066825000631958a062791710625ef6705ef81c705972c62058fe465057a9807053e35be0534535604cdcddf04c9501b045067c30443f3b40437b9390380d1ed03517728034ed167033c4e8c02adce5d02a8436a02a2f64502817c7802696128025964450250b00a02468cf00243d8e00238abf101c97a47017dc4020167cc6c0138fb1e0114349b010a199700fd52e900ac60ae00986654006ee01f006911f5004f7c88003e203a
  | 5, 1 => 0x139a6298139565d81355088413159bae12f6bc7412cc991c12a72bfc121a8d4711c4fbcb11b7401f1185a9291161fbc711580a2411066ab810da0d0b10bf14d81075e0b5107140fd104da54e104af8111011e0ea0f793dbf0f7400170f49110e0f4519140f4340250f3b215d0ed6b4fe0ed4651e0ea637680e7533780e44e3c10e150ee20e063e280dc678440dace3cb0d8d743f0d7835580d52c1830d5091b60d3ae66e0cf7a48f0cc676c40caaf7b10c3864800c2f3a400bca96950bbea8a40b6871550b28096c0af1ee9b0ab94ae50aa7ee770a9866c40a883ba20a7fd10f0a3335a60a166e1209e91a7209e7924d09d61eed099680aa098d59870974aac8
  | 5, 2 => 0x1cc21fd01cb122f41ca641c91c7d5c711c768c441c62285a1c483d071c3712261bce423c1bc07f031bacc7e01ba1ce181b8a8dc51b82c5d61b42bb1d1b168ac81ad5ff031abc158c1a3af36d1a3777e81a23d69019fcdcbd19ec0d2519d1d9d019a8f8c5193954dd191ee2aa191574eb18fcf02218ef80a218c8433218c0e870183981821836aa0218227aa917e2375c17d12db817c851ae17bf6ad117468ce11715dc3a16af3b84169a677e167f6f6d165297ef162d564f15f4019d15d2ebce15b193c0158d7cdc1565412c1548d0dc15137d0a14ef6d5d14d2ad6c14979c6114700ca8146828251437e3f214339ba714061ddb1400f31a13edc3e413b1cc27
  | 5, 3 => 0x271b9435270fd4a626b3bf7d25ff62c325ef70e42595e1ab2577a32c25662fd62562a32b2500288924eb030124c9b72524bcc62024af74b5247546a12471e6292453441c242dfb1e23fefea423a34c51236b158a23199b1822c25e2822b88f4b229f9613225b5a372244909422208ee221676805215b486b211cc75820f73ddc20f0372320daedd020c261c120a5498020861a812049a926201fcf13201243201fa5a89d1fa0a2d91f98d9aa1f90ead11f8672b61f6e5f8e1f389edb1f1fcd2a1ef97c851e95dcf11e8492181e83d4711e7dfab01e793f2d1e4e2e471e473d521e3f81531e3a5ceb1e1fb9d01e01368d1d9e6b271d7c0f171d40910d1d11be5d
  | 5, 4 => 0x2f9506d12f866d042f5bbe182f38649c2f09e51e2ef114292ed25d4f2ecf77882eb5d9502e6e6c192e5009002e3b45c62e0ffc952df6c79b2ddd8cdd2dabd52b2d9fbbcf2d75ddf52d37f70a2d123d922d0d630f2cf85c432ce165662cd6df882cc20eae2ca818682c4752d72c46dc782c1477fc2bac0f402b73e7a02b588a182b2ee90e2ae0b9992a733ee62a4d5fd82a4617db29ee46df29d2eb642992ad562922d55629126df628d739ea28c96f2828bff20528bcc5ee28ba3aa6289c1b6a288d6fa6288b493a2850f5f52837be2a283018a828270d9d2820630d2800360327fb937b27ed2a2c27a898da279fff1b2785c586276632ea27396d18272d6c05
  | 5, 5 => 0x3963992e3949cc9238d9449138b9551c38b0729d3879e34d385dc4b538360fa438312f9e3824ea5637d5a07337aa793e3791cd4d3791045b37796299377274db375be4173753c1993748bf46371896cc3713b6e03706819d36f50abf36c89b6c36b14d6736ad77513623bc5335ffa47d35e3187535e148e0357dc2ac3554f46c353875b6352bedd53504006b35012b8734cc8d54349ff814348c4dd4347287a1343cd15b340a6db833e0a92533b4bfec336e0655331570fb32df63cf324bcc6b31fe5212319f5b86317acda03156a3eb314e8a3730f7a67730dee38830ce91d3309866a830982e02307d51f03035807f302b270a2ff9b2102fa822112f9ea2c8
  | 5, 6 => 0x429ce08742826b204262935f41f221cc41a7b3bd41a6c1ad418e22014153e4d940f57ed640dbd6f240d6c0db40b64eaa4073e8ba3fd3aa483fca1b5c3fc1350e3fb4d75f3fa8c0033f6e317d3f6bed2a3f6816a13f5a577b3f3e82003f3c34dc3eee61013eea7a0b3ed31f1a3e9dc4583e996dee3e824b7e3e73e5a63e6c50193e46cf5b3e0dde593df04e4b3d60f9ec3d2a12e03d217a003caa2d903c9017963c7dbaaa3c2e994f3c1b7fa73bed797b3bec335f3bd074a13b8e36f83b76a4603b576e793b2368223b099a9e3afd32f03ad0e4ea3ac7160d3ac022343ab758ef3a8d112a3a81bde53a68fe3b39d0673839ab8c20398628fe397f871c397bd0ed
  | 5, 7 => 0x4bfc22cd4b88966f4b1fa7bd4b13b3664b11249e4ad971884aa0734b4a7500bd49f52a5949d46f8a49ab1d4349a5e3d2497af4c94949e3b349337caf48fb64bd48faf58048cfb5f248c2d1d048979a424895639c4887bd134847aaaa4826e7ea482141c347fec9f947f68e0d47adfc3f4778919e472985db471ba7de4716129c4700e11446dcdb6c46d64d8f46cd4e57469aa7e0469996cf465417d6462c3b344617139e4601c74045f953c445bb828f45b524e945b42509457da1874563b193451271ae4510386b44fb117644cb22ed448041334432a09444303dd343de9b3543cdc83c43cce8b74377149e4369c8714360c3c24337e7da42e622b842c31dc0
  | 5, 8 => 0x54891c625455a8f354523ffe542ec07853dd931d5365f53b5320ab7c5316cd0e5301f57052d5860352cf5d3752a1bc80524ad8515227bdef5219df70520cd86251f14e8c51e201c051d43abb51a45736518e2c64517dbed550fd0fee50fa51f650e8476250ca50975075bd9c5068fbf85065a60b50452c2b5002c08f4fca6f5e4fc844544fbd83324f9e1eb94f86a0994f5de4374f56cc914f4937e04f480a9f4f4201dd4ed387324ecd37a54ecb9e574ea900664e8539ae4e8103fa4e80b4664e657f624e64c07f4e0e02e24e05cb264dea04bd4dc146234d887b4a4d4a872b4d1c03c14d06cedc4cf524b14ceebcb54cd710e54cacd0614c4b0abd4c425abc
  | 5, 9 => 0x5e53c8165e4f30145e1addc65e007cba5de24ad55d5b6ce65d5752135d5510f25cf352485cb8c1415cacd2b55c3f2a145c1222845c02eb9d5bdf0d285bd630df5b9c13115b7594eb5b5e1b4f5b3f2d405b39889a5b0733695b041cce5af9f6625af93d455aecb3a55a85f0075a733c5e5a48a9245a3027fe5a21c95e59c29159599ca4245978f7d25976afdb59648c8c595a957a5906b1825903ab2f58f909d258b675d3589aabb458611359584bc6fb583e62cc581386db5805824a57eac9e857a288645743a218571522a8569811d0565e0ced565bbd4356485ad656388d395622a61c56026212558a02f1555680795529b978551f8d6854e6e04254da28e6
  | 5, 10 => 0x6716144b66ebb3026692d8d7667a8c39661ecf21656a1dde654df71864ebbc3b64ce9d1964cc608064a39c2b647c256f6456d81d644c3e856442fd316441c397642a7b8a6428210963f7e3ad63d914d163cf78b063ca039d63c74da8638911576381d55762aefa0d62a62eb062976ea96269a1e56250d7226244eb71622016e562146f1961e4504861a7e3f2619d4e8e619b52f7618179196155607a613157b8610608c260fc613960f76f65609c975e606c85b36023c86c6015d848600da1ef600a4c28600139965ff470145f907eca5f80abbe5f5493335f23f3a35f216a785f0993745f0069345efb9ae05ee82c075ee07ed75e918ebb5e802ba85e749d5a
  | 5, 11 => 0x6f435b016f2202c66eeeae436ecd3e056ebe318f6e5fcfdd6e5c223f6e4156086e3fa16a6e31283f6df9663e6df8b9b26daba9896daada666d8d8ded6d6874766d4444126d10495a6ceffcf56ce020e06cbd3c196c7a27b96c3c7c036bbf964a6bbf8aaa6bae8c476ba44e3b6b5b8adf6b21459a6b1a8e326b07d8f66b026a156ae0a6816acfd23f6ab3b4da6aabe52d6a90cfec6a87c5876a5585a86a4a1a9b69ec881f69da05cc69c9082d699ff2fb6976b1c86955e832693bc8d9692fd76b68d8252e68ab3f3c68a80ca86898b0616887653c687dcc2468714bd6685095c968462d29682f94406801706367d2b18067c09c51675d89f767571026672e1b4a
  | 5, 12 => 0x779ae619777abc857778b119776f3dd17735beb97734a68a7711012b770e328a770027be76d82f2c76d2a59476aad3ed768f379e76747b4576393bdd76379a2e75f3bcb575d482ab75c37e8075b4d41775ac592f7567ebfa754094687523447e7520501c74fc81d174f355b574daa42974bef4e5749ad6dd7412bf6d740eb3e57408022473ef7c9073a39fb2732bbfa4731bb761731a53da72882e277285814b7267f35f7257a1aa7256ce11722c3da571caab797197feb57167d63b714f29a4713c475970e348bd70d2658170bd61747063a8ee706130cc703ee9276ff502806fc90c1e6faadd7a6f6efeaa6f6e0d1a6f67929e6f57879a6f54c0aa6f49388e
  | 5, 13 => 0x8037d3bf8036bf718033aafb802a4eb07ffcf57d7fed664a7fc364157f96ee307f682ecb7f50cdfb7f4277ac7f421c267f20adff7efd06a87eea09c37ee2d7427ede51d87e7ff5d07e6d4f2f7e26deb97d838f0d7d648ded7d5ef51f7d5984787d4f79677d295bfe7d1746cf7d05cff17cf3ac1c7c9be8d47c90cd1c7c817beb7c74a8b47c1ba1ea7bf20e127bf141d47bb665dd7bae2e577b4018707b258ef67b2224e97b1b024d7ad9fbc27ad164f77ab527367a7a6f627a5b21e77a56b62f7a3f12e77a1d0df67990c381798c3b3679805c3f79094df07904442878ea434678e4f3ee78dcd892789e349a787a67d2785a568f782aefd277bafbc877acfb48
  | 5, 14 => 0x8a79bd2a8a2d682a898fc7f28987d9d0897ea645895e89b0891ca54f88fd821288833b9888109de587fc641387ed6a9387dd27ad8763cd108709650086e87c5286e84d3486c4b10e869a4a2c868e0434867ce0f08658c14a8625f26785b70a0485ab018f8599a0e785850d468574cc5b8563557d852e3b11852a87ba84cf810684b2040b8475898f84708a7a846b70f6844f939e8406974e83c16aaa83b030a283ab68de83968c15837ad2f1837523ce8374aeb8835c9f6782d4a20582abf92082671e7982474e5b823f5e81821294d181fcf89181ed294181c9874281be6811819ea799817f01a6817db50a810637bf80dd381980db3d7a805e4680803a2a56
  | 5, 15 => 0x93a8939693955378938c7935934643529309299a92f1b3f39281d37a92564d79923d9b9e92235da6920d63d091c2378d91306cef910baae391082d03910595b0908ff0a8908cc9bc908c553a9044b26b8ff5bdbb8ff554a88ff34bb28fef6c8e8fdd365e8fab40548f8310798f6d9bf78f5abd2c8f3c2c328f32dca18f291f9c8ed397028ebea86f8eb4aff28eac02618e7133f68e5ab2b18e01ae768df5bafa8dce981e8dc0ecc48db253fc8d1854288d11a6468cd3a03b8cc3cc0f8cb444808c9572518c9264a18c8352068c322c8f8c2483098c1755da8c0fe4ea8baecf4d8b6b96578b60a0c18b4b12418b2ef3a98b2252e38acfe98f8aabc59c8aa1b2fa
  | 5, 16 => 0x9e710b4d9e5c61f79e5c5f459e105a449dbc66ab9daaa07c9da88ab29d639a219d5fc41a9d4beaaa9d27c25a9d181ac49c82badd9bc65c799b74435b9b266b5d9a8fbde89a5a6a169a54efcb9a4249c69a3f85aa9a17277a99f6107d99b28f799993609b998df27b9965b4099947e02699317bc2992a803b98fa57c198e4d8e798e14fa498d3f11698c37276989ec6b2988cb18398142e90980f19ee97f8647197e3a0a297ae671097517027970be8d797016cc796ea0920965c3e64963af765961385c1961055fb9606470896048c0695f461ea95cf9dbc952b21009528877394d5ef6c94c02acb94620bb9944ea5d9944b6395942b6418941b522a93ed2474
  | 5, 17 => 0xa6aec211a6a23577a67558c8a637242fa62cfa94a6053546a5e21e32a5d52651a5d32464a5909632a56224a8a558d593a50fa170a505d293a5047a27a4fc2f27a4f61575a4a58d52a4993af0a46de622a42db614a42154e8a3e95c40a3ae2370a39daec0a3951b53a2ec0ceaa2d460fca2b948f7a2b5fa12a2a7483da28eb226a2699051a26232bfa2156acfa1e918e1a1aeb00ca1acd843a19955e3a183fe71a17dff32a17cdc5ca17ac769a170b184a128e05ba0f3b4eca0d2c46fa0cf6af9a0c68275a0c2fc41a0bb33b1a059aa3ea03e81c69fed32b59fb2b7a39faeab129f6b5aac9f4e9d019f4bceb49f0ef6c79f09cf049eab0d049e9330f99e7dc5d8
  | 5, 18 => 0xb0aa6afab08fc070b06b1f98b04aff0fb037bd74b031c12eb02c9bdab02004d2b01e4043afe500c9afca8a3aaf803ad2aef566a7aec1dbffae7afdd8ae6a9ef2ae3100f0ae30f078ae2ccbb2ae105c34add68ed6add54bc2add13aa3adccb9e5adc3d6efad97e301ad8a1ca4ad3a8a5cad136c21ad0156f2ace6ec27acd473eaacad1ff6aca39e09ac5a9cbeac586e7aac56c1b2ac46b9e3abfe19f6abeee8e7ab464fcfab1df0d1aadcceb7aac2c02aaabd8676aab7a856aaa7514faa85cc87aa613505aa5919a9a9e53cb6a9c6b6bda9116abfa904cc60a88710faa835d8cba833d281a7ea4c53a7d29b81a79d4384a77627cda75e0bbca6c30510a6b55c24
  | 5, 19 => 0xb94e4628b947cf11b937b413b930bfddb8e2db11b8dc38a8b8bc60e2b8bb2bd1b8b33fadb8904d17b85ad2ddb81f260cb7c737d0b75f5e65b7453f1eb73358d3b7142c25b70dbfadb6db8c25b6cb7389b6af3722b6aa7c28b6a68c6fb69b6b44b67cf4c0b64f43d9b640b9b4b62cd184b610816db5df1b0eb5c14ba3b5393358b52eaf68b51d2f82b4f0efcfb4e58fd4b4585698b434ab87b3e3559eb396f60cb33db4a7b324dd4ab3210e8cb2f0e612b2d2688ab2989bd8b28ce647b2866730b26d06cab24f353db211d1ffb1ecb8c5b1e904ddb1e48184b1ccc9d4b1c55dadb1a68fc7b19d3883b1668a45b15e3919b104894fb0e09771b0bc8395b0b8b771
  | 5, 20 => 0xc0e09d33c0e05151c0da61acc0d6ce56c0b57f9dc07cd87dc07af033c0749583c06be719c0254fe5c0167f42bfafeb47bfab5b33bf85a710bf5e3455bf49aecdbefb0878beed9dc4bebf912abea55cbfbe90b99ebe6eba53be3d9487be386745be2cb9d3be10698bbdf91ba5bda4b1c1bd70fb89bd55f37bbd40b1f6bd3e0c35bd1b498fbce36aa2bccce109bcab34c0bc977e38bc77a265bc589bf6bc4b0027bc25b10bbbf5fe41bb982f74bb90a1b4bb7e9418bb6aa95fbb589430bb329a94bb2a4202bb2a0581bb2835ecbb23209fbb21c4bdbb189622ba7a4802ba3c8dd4ba37b47fba274471b9f547d0b9e8ceffb9e7433fb9d1fee9b9c4a551b95968c4
  | 5, 21 => 0xca3fb38dca3236b8ca16f72bc9cb33e7c9b9e5bdc9b5e9b7c99f7fb2c98573eac96be8dec9422e88c90d48efc90b9e2ec8d54373c8c715d6c8b28072c8a317b1c8903a1dc8718c29c8235a03c7f12a6fc7cdb0c5c78979f6c76ff7dcc758d3d0c7041029c6a01997c68e0f49c63c6be2c63b13e2c60c3c7fc5bad5c6c568528ec547a81ac52e13b1c50fa65ac509cee2c4efad0fc4e2c603c4a1d934c43e57ddc437bc99c40dafefc3ecf933c3c6113dc3ab33abc396a6c0c358e426c2f46ab5c2941238c239eae4c238c192c21489f5c209b1ddc1e75657c1ca2929c1a99e03c17a44a0c177ecbac1626cb3c134eee7c133206bc11712cfc10a9bb7c0ec002f
  | 5, 22 => 0xd3efdc64d3df5d50d3ac6c6ed34cb832d313335fd305d4d1d2be953ed28cc6a6d21b0960d1e2f976d1b5fb90d1ad8673d193ae88d17ce429d17c5b89d1346ff6d1200974d1104c56d08ca72bd08a825cd053b890d02645a5d0205e94d0183781cfd8a05ccfce671fcfb30df3cfaf5234cf9ff336cf6cc942cf5c4606cf57ecd7cef20a4fcec17f1ece7c69a0ce740dface398335ce1f082fcdfd3b6dcdb345dccda88669cd457520ccf666deccedb693ccd997edcccdcfd9cc971423cc821c91cc7e614ecc5debf8cc4e273acc00aff1cbe143a8cbcdd55acb941d00cb2ed090cb14ec9acafc11f5cadb53e4cad6b873cac26f01ca8d0031ca7f443eca474afa
  | 5, 23 => 0xde2d6342de0ae6a7ddd46536ddc6ff0eddb21a95ddaf8f04dda139c6dd5a73e7dc60f6e6dc530333dc47991edc3a8c0ddbeff9aedbb91abbdb6a16d2db42e34edb28131ddb2598a7db10ab2bdad0effddac5a2b0daa98501da8a5e46d9f9b5ffd9dd0697d9b9ab46d9a45385d9a2638cd99d3e67d991b12ad982cc04d975ad84d96cca43d94e0fe4d93305b5d91b71fbd90f2aead8e807e8d8563c3ad848c9f9d7e9122fd7b0a2f5d78d3bd0d7262669d6bfde44d6a05dc2d65523a4d6060bdad5f84034d5bd52d9d5bd2fc2d5a5d0f9d57200a4d52a6487d5115c6ad4cf8c72d4cb5a75d4ab505ad4a9cae1d4a28163d469b566d4683e24d4323b29d41428e4
  | 5, 24 => 0xe7bc92d5e7b08ef1e78ad77ae75b5c25e7426ccde7333aade72085e0e6ec811ee6be5368e6789d9ee645114be63362a3e61dcecae617c56be5b0ec9ee547c4e6e4d76bd6e4aa83f8e491d97fe44287ece441f7e0e43c9aa6e43552a9e424ddf9e402a847e3f88b04e3f455c6e3e16eb1e3dd81ade3c0dc8ee3407830e327f68ee303d740e2799eaee25bd20ae2188066e1f951efe1f0aed5e1cf273fe18b6400e1393ec4e12fb311e118a3dde0f2ed28e0e59b16e0e390f8e0a44089e0985d5fe0921bb8e08382f0e070271be040e36ee00f53a0e0070a0ce006d5afdfc2dbabdf696366df48fafcdf17cf94df08aaccdf03ce92dee39130deda9a0dde868e92
  | 5, 25 => 0xeebcf30deebbc822eeba4d4ceea21733ee3918e7ee1f123aee13fb4cee13bf4fede4d298eddbc23dedd4dd0dedd4ca55edb838e2ed9cff5ded6c87dced4d574ced02cad6ecf1c63decf10537ecdcb3bbeca47703ec9f4305ec73fb92ec66c5b8ec219c7cec1b2fe5ec0843c8ec0735e8ec021dd5ebf74168ebc78dd2eb9fddf1eb8b916deb831a28eb6dc3d1eb45deb9eab10aeaea470618ea1fe0acea1a61d8e9fc6df5e9dd17cbe9cf7a41e9ce3730e9bee8a2e988b0a3e980a0fde9362310e931f271e8d1873fe8c6bf44e8c45001e8beb256e8bd5239e8baf63be8807b57e8653708e862d433e856240ae8430c17e842d56ee817ac5be80828e9e7f355a2
  | 5, 26 => 0xf97c5a5af97b9288f91e719af8ecbdccf88bfab8f8726b74f861c526f837b740f7cc6e57f7c0f571f79dbb1df7732ab1f6f63e66f6f58ac5f6de9ce3f6b8b2dff6b400bdf6acffcdf6aa54c8f6a4d097f67f5264f6529265f5cb8fa2f58a77ebf5735f4ff53c9552f512e7d7f5075912f4c71e35f4c33071f49a39bcf47c9a06f41e2545f3e9eebff3dd7f17f3d7f39ff3cc9bfef3ab4c59f39ae1d6f3868e76f379b2ccf3781bb0f3741d51f36ec1eaf2af6182f25cde4af2550e18f238abeff210bb7ef1edb97ef1914220f16171a0f15d568bf1488858f0f24ed1f0e549b1f0e230ccf0174611eff99ad2efcd9414efcaa266ef6b1713ef20f2d8eef53c0c
  | 5, 27 => 0xff52c71bff39f59fff3065b5ff29fe06ff17e8d7ff0e0a69fed98dd8fed32842fe69f7aafe68bcf5fe57c431fe5135a3fe35fddbfe2be0fafe17de99fde521a6fdd40ffefdbc2385fdadfdabfd787675fd73fd37fd2d4e40fd27de94fd105e17fcfe7337fcbb9093fcac3076fca003c5fc3b04a3fc273aecfc1d3beefc122051fc0ed011fbfc0ce4fbfc08b1fbf86762fbbec541fb95fc7bfb94506efaf33d4afaf0e6b3faeacbddfae00e14facb11c0fa875094fa8087a7fa7c7709fa4570b9fa2141bf
  | 6, 0 => 0x66da5f0064b0def064a85800641460f0628cfec0623577b061ef1c605f2644e05ebaddc05e9275005e9081b05e5b50005cddb0305c64575057e6b8d057b9d400577dcef0568cf5205616d1d056137be05427a1e053fdb7b05353e5e053453560514ee4f050397dc04f0fe9b04e185bf04de437b0489093204407216043f57a20428335e03ff14fb03dbbc9303c392080385c6ad0352024a03460c970337b92202f700fd02e789ba02ccca40029bd3ac029534ea027cfacf01f2c0b801ce84a001c34cd5018b3ef60171f03a01675cc8015dc03d015a854101487c400101d65e00edfc5c00e448e4007e1eec003e203a00326c1b002d12cf0015f05f000787f3
  | 6, 1 => 0xc8240e80c7273cf0c710d230c678d7c0c562f910c52257e0c41349c0c23056a0c2061e80c0820c50bdc0e820bb393cd0ba350450b68146b0b31ea9b0b2c56a00b10a0360b0d76590b0c4c850afc247b0af1ee9b0aec0c210ae4e6ca0ad9824f0ab4adc30a7b18a60a745a140a55905e0a5425c50a2640810a22e8a00a11b0e409f893ef09e86dfb09dfeacd09bd6021098b4d37097b22780978b3f60968ea900941a120092d16930927d4630923517c091f916908fca0ad088e27220870804d082d3bb007c3219807baffa207a6a24307a1365807956c210783968d075a67fa0743e59d06eb7e8706e7938806d7d66a06d7b5b906a665a706a6168f06922bef
  | 6, 2 => 0x127bf8c712550207123608d912306fd01210df1811ba513a117b9b0a1176efe11175889a1165a455115fceec115be935115886ef110a812c1108d4d81101e1dc1100b5f3109c26551095e27e107ee8e4105f4338105e97321047ecf110418af81015036d101459470ffda3820ffa72b80feda1fe0fcfe9da0fcc8af90fae7ada0f9caeea0f9401e00f92ec070f7c6e260f73c17c0f6bdd990f69eda00f354f3a0f2a314a0f1cec940ef839870edd2cae0ebd3c3e0e9f36a90e7023560e6f20110e3b6a980e28fd9a0e10540d0e0482250dfea18f0df2a4000df09feb0dee37fb0de2e4dc0dbb5ba00dbaa2400d8a78630cd7298e0ca0a5620c97f5190c920be9
  | 6, 3 => 0x18b491b9187d2c39186912ff185200671849264d181b8b1217ecf12017c1a69d17b9864b17504842173d961e1735155d171b592b1700d79216fee0ac16dcb76216cfd34016afde9316934367165fe773165526b71650005c161cc14316166c7c1603506515f226d115f0710615e5e4df15e1e69c15d6ddb415aa881c1598b279158493d31569adc7156609b4151614f51506041f14f99a1c14de6d0414d49efd14abc54614960e581468282514669331143f18e61435616114313dd81411d724140197f113e581fa13d1cdf013ce79ba13bdfd781384f36d137eecd01377275b1375a6a1136c6a5d1348d9f81337fc1712fd72be12d89e3212a2c9fe1290b4cf
  | 6, 4 => 0x1f2e1e481f17085a1eeef0571ee177821e5f99cb1e50ccdf1e3a5ceb1e2cc11c1e1cfc8a1e1b95bf1e0a5f821dce788b1dcd6a421dc24d771d96ce8e1d76565b1d6753d01d564c401d54c6c71d2777031d26e0d21d09f6e11cf431111c9ad84a1c139a9b1c0fb4e41bf470101bd33a4c1ba55a2c1b92ccbe1b8af34b1b81cd471b77164e1b6caeea1b687e8b1b130ee71b0ac53d1afef6831ae6a9b31ad032d31ab2c9e81aae3e671a8df55c1a74ad3d1a720e0c1a5963931a4d739c1a31a91919fcdcbd19df6bdc19d207ad19a50bc1196f1ee6196b3a75195a4f7b19530258194269d719357e4219320129192fbe8e1922ddba18feb47618ef80a218bb7a53
  | 6, 5 => 0x23e4002023d8905223cd840723c6430a23c08c0923b3ee7223a34c5123a286aa23941d5b237b1c762373bfd22371b0c923709e9623625ab6235480e72319dfcd2314e1602301f35422fc448722fa2c5b22c25e2822b88f4b22a4b1e52291ecac228b14462284c7462277616a2267b8212261de9d224a02d2221b0c0221e5d39421de4b0821de019b21cebffc21c873e221c66de121c3601121ba231321b7d85a219303ce2185dc32210d230520b91fcc20b40ba020ada2c3209ca4e0209b4ff62098a0e720940e152091f630207423b82049d2cc20487984203837b62010e18f1ffbcd091fed9efe1facb8561f9ac4421f8672b61f7033c91f57c60f1f3a673e
  | 6, 6 => 0x29daaef729c39fc3299096fc298e8cde2989d5b82988f4a62976bc8a297347f9294f40c8291d9294291b2301291274e628f9de4e28ee289a28cdfb6928bd821a28bba05c28b930c12846b1d628436f922842b051280695ea27ff330127f6552627ee460627d9732d27c638b927b91a1227421708272ff80427256a4727234495270fd4a6270a711d26efd9e426e19bf926b5e28d26ad9c3b267f611c266640a3264c146925f8b07325c18f4e25b00f6825abdd022583cfb5257867b5256ed3c325631d91255da87e252878ec251e7d0d251cb63825157a3824d91c0624c78b6d24c565e924b5df09249a15122481ed0224665827242b138a23fec03023e9c987
  | 6, 7 => 0x303c473e30321a8b2ff352832f7931982f64f1df2f64e3912f5271102f3d66202f0ee2af2eea24e32ecf77882ecb472b2e8b00b22e1d3a072dd0ec1b2db5bf032d9fd0cb2d8b6c982d75ddf52d5d0ea22d55b0c42d532f8b2d4c41cd2d0a824b2d08502e2cf83e222cecf3c62cdde00d2cced7b12cbd14d92ca2685e2c999f432c88de272c66de412c62f80d2c5399fb2c46dc782c3f8a0e2c2ba6c32bd5ac642bd1d9282bbb15d22ba4da732b9c39e52b8ed06e2b7765592b6daaad2b6770802b4d31872b3ae9632b249a942b13ed9b2adf57cb2ad312412acf6dba2ac37c4c2ac1145c2aba8c132a8ea8492a3f0c372a3e7b422a357e642a0b91be29e43aaa
  | 6, 8 => 0x3585e6253583217135745e4b3557b0b9353688363527df7d351e7a0c34dd380434cc12b634cad06c34b9cfe634abde5834a85e03347fd919344401ed3418bfb73407041a3400e6f333fb984033ebc40c339d354d3374fd1a33392e5332f67c0032f201fe329c91c332731c7c3262fca632510655323d745e320acca03205e4bd31f4d5ad31ec2d6d31e811e431e4c3fd31d28e0831b0149c319f5b86319d7b9d3169ae3c31684e1f3165f221315cb0ff315a125c312b773d311dcebd3101b1fb31011ff030fe814d30e710b830d6ffe230b82fcb30b5a7a730a95f2830a66ce4309ce17b30748fec30730705305d61bf3050d727304f465f30468ead3042cb2d
  | 6, 9 => 0x3bea5b103be97bf13bd19a6c3b892fe53b71d4df3b6bce423b6818073b64af123b576e793b502d9f3b2eca0a3b28c1d23b26d2b43b1fe0173b099a9e3afcc8723ad2bed03a99cd933a7898cf3a5e13cd3a40611d3a1ad8d53a1853d03a0852713a07fc2a39ddfb4839cc30af39b8682739afcd92395470d8390e61663904469838bfd96338afa8b638a8db4a388caab038840a553812241037ebb3b637d38b0437cf744d37a5794137a4360f376aacd63763c8813753c199374878f83726836636ea1f8436e414cd36dcd79e36c63be936b08dcd369f941f368d114f366d3fb23654b14c364b765b362be7c5361783c23602a4dc35a713cd35a2d5933593237a
  | 6, 10 => 0x4393fe164391b9cc4386f196438160874380ce2243324c7a430718c442f49d6e42f06c9f42b4106b4299dca0429692e5424fa5db4222ec90420b41fe41c74fdc41b760cb41b2e95a41909a5e417aee89415b1838411d624240f974af40d5006d40d05d9440cf1e2140bef22d40594fc7401bafd94000f4103fd834593f84ea353f4a0a253f39e39e3ef5d9d43ef4a0a73ee302ef3ed68a613ec392be3e8750fd3e72efb63e6f38e83e6c50193e4625c23e26948b3e13a7d93e084d953de4bb3e3d95d1eb3d8289b63d6e2c573d58e9073d4535a23d3a40dc3ca7f3e73c9c72053c887afd3c7474d23c6da0a33c699caa3c19bdd03c08d0233bfd31913bec054f
  | 6, 11 => 0x4a4ec00f4a378aeb4a37336b4a2c56734a2496634a24911049ee35ca49ea030f49c5e59b49ae51e1498f96eb49731ab44970cc8e4970832148dd25c248adc20b48a92a29489f355b48836b2b487bf215487a5824484382db4832244b482dd17c48201bb6480ea6f147fd92ed47b9064f474bece2472d45c846c8754846b0fd4046a41d8946671f6b4642c8ea4620bd9f461ef91d461e5b9b4617139e45ff15d745dc8d8145d2da7a45cfb2b645c9a95745c8677945bf42a2459c1d88457f4817456d3939455e3a5b453e304045140b8a450ad5154508c8af44e6008944c51b0f44bd1c37447565034415eb2143f29ca543daf33c43d9318343cdc83c43aa6ef0
  | 6, 12 => 0x4ff9332d4ff25d8b4fefb5604fe91c144fdbdae24fbd83324f9963e44f9553574f8f0bea4f7c86524f79afc24f45f8dd4edf0f574ed2d6c44e9eec544e8c8c1f4e67451c4e3499d14e33f8694e2917324dccdb544daafabb4d868cf94d81105f4d78c9c54d6c54754d6632dc4d42742e4d279fae4cef03354cde36fb4cdcd2734cc2988a4cb5f7c44cb46cdf4c7768a74c4bfaa14c178a704bfc730e4bfc22cd4bf9cd4d4bdea0354b8a6aaa4b832f6a4b791dd44b72c6b74b71628d4b6b5e284b533f504b4df22b4b3c64e74b3bdcfc4b3137db4b145d0e4b0c16cd4b01c3cd4afbabf04aeed4c64abc2d084aa68cf14aa0734b4a9c29114a9126f34a8c0008
  | 6, 13 => 0x5623313e5619e38e56115ce056051e0755cbafb455c828bd55a2a0755580c955556ff8b7556d32b15559dca5555082df5544f2a2554397535528f85954e8324a54e0222254d9e833548d69655483fc3e547c2765547061935460fa4d5460e8b7545da673543c25c1542ec07854070b6753d1407f538c3adb5389d78b5387a1d75376b46e537675045355dc6e5344c41553351e9f531e9afe52ca7d6052bc4f2c52aa118b52928e33521e43e6520b27425202ca4351e2937551be54415188f9895174086f5142afcd513ea062511d11b75113558c50fcd15350ec74e050d3c35450d2274a509d89175097bce75084d2bb50524d50503fa742502276165002e881
  | 6, 14 => 0x5bdc3baf5b9368795b69a3745b5e85cf5b5b18b55b38b71b5ae23bcb5ad9e5fe5ac8c95f5a8c2bac5a7d691d5a6a69b15a69964c5a6795f75a623c055a384e7a5a2de23b5a2b96ee5a1b908959cec2aa59cca7fd59a5a379598e4c1a598508f1597a6273597745835962f40759599f2a5929e4ca59135b3d5912750358f9fee058f816ee58e90e9258d5ebfd58c1b66f58bcdcd058b3d624589b08cf588635885865c739586113595819fe8b5813a91258118ce657efe34557e61d4357e5053057d54cb357a8c74d57a065a5578c603c57739fe057733f935760c4575751334e56fea4e556f5181f56ea267d56d3635a56c9ebf1565a86705643cc845625c89f
  | 6, 15 => 0x604338f96033e78f601f0c93601235f4600da1ef600143e85ffd47f85ffd08785ff763025fe6e6e45fb5d0f35f9de47a5f7a2cb35f63c78a5f5a376a5f4ea8085f4d2d325f32d0da5f32001a5f2738e95f10b2e15f0506235ef73f025ecbf8cd5ea6db325e850c2e5e81c4ba5e77b27e5e5e49815e59eb7f5e4b18c85e15e3db5e0f9ac35e09a81d5dff67c25dee83095de64cd55ddc3dc15dc31d8f5dbb62485d83e51d5d7d7fe75d77bd705d6620b95d498c765d3756e95d07e83c5ce2dfd85cbe457c5cb119c15cacd2b55ca1b3e65c98bfca5c8e8f155c780d945c5a6db85c54592b5c4c516c5c2ffecf5c1f20165c16ee815c00a3b75be894ac5be879b2
  | 6, 16 => 0x66a3465166642942664ca8b2662cdfd16629bd6166018b0365fc78d765c0b42965ae7075658f97216580f8fb657ecc5b656e6e64655cf841652c7bf3652630fb6523195664828e59647f185d6472153264705efd646bf38c644cc9fe643bcb12643589ab642dc1bc6429b5e364183f0563d3333063d312a9638bcb0a638a0c1f63675adf6367117263498d61634917dd634254ed63047d266304566562fe4fc862ced27662bc853c62aaafd362915d78626ee82d62630fda625fb249625a275662245fcd61d226a761ad5a5b6199edce6199633c6174691e615f54986123d419611226aa60e5074d60e1a5e860d17c1e60bf039960a3d81360913a9b6062dcbb
  | 6, 17 => 0x6d13ab906ce020e06cd9f4b06cce0bb16cb195b26ca9fa8a6ca500376c8bb5206c84a0df6c512b576c3c69696c2814d66bf4d9e66bf35fce6be96b8a6bca2ef06bc496fe6b8547cd6b7cec296b72edfa6b6f1a7c6b4bdbc06ad8509f6acb8ac86acb8a7f6a9871416a51b02969ef469569eb6c7269e2276169c7776269b4314e698be1a8697534116951cd956935906969311667690f67a568c40ae868c3667268bd3f0668bce46d687437c06833f4b16813567f6800b2bb67cc095a67cac91067c775f567af9bf8678b68cb6768cb3267542b2d67410995673a33e96728f69667243b1367219c706716144b670f649166f5c98966c4266566ac327366a95d44
  | 6, 18 => 0x735d5bff733a260d732946597309035472f1ddfa72df9ce37281564c727de74a7275b5c6725c5a2d7257a1aa724162bd722cb906721937e57206e5e27204dc4a71f6c46271eaad4271e6719671d619ca71cc713371cbdb0471c4bba571b1e52471992480718e5888715e2f1b715afeb47155c10c71471750713e2e7471386b8c712b463a70cb5ef3709a48e47083391870623c24702733177026a4b66fdbfcf16fd5d1c06fc4a5d16fc495596fc353656f9970e76f93bac36f6914c26f577bd06f435b016efeedcc6eef96c16edec09b6ed965846e66efe46e66bf496e5434c46e08a19f6ddefcc36dda5ec46da9c13f6d828dc86d6d03556d2b11b26d222f23
  | 6, 19 => 0x78fcda5b78cea3c0784909577842dc03783a315077eacc8177d9f843777d5935777a736e776b44067758ce98772f819276ccd83976c9181876c17a0076bc079776baf87b76ba7157767fc3f976575b6b7656d1117654268e7642dfbd7634a6737619a4e775ebfb7975e6061675e12d5a75dcd57775b076507599fbc275938d1c7589f6ca756d0a947560adc5755c300175583a767553144e7540f246753efa30752f7260752a9aed74bd32f274b2041f74948f0574570b267446ee6574410c4a7439b3117436c2fc7424155a7413b1d37400abab73e1b14d73c6843573bb68e873a8733e73a54848739c31ca73805da67377f23b73779d9173774c1c736dd3d4
  | 6, 20 => 0x7fce01437fa40e6c7f8cc0867f3856a27f3023327f04a06a7ecb957d7ec539d57ea065497e770f837e5db2f97e3ed9a17e35b85d7e1781107e0b153e7e050aab7df9641c7de3719c7d6c4eba7d62a7a17d504f137d3521fb7d25f4d57cfae4b67cf4de197ce331f27ccd03947cc86b287cbde6e37cb5699e7ca0b6b27c9fbc7a7c7887547c65767e7c5fbbd27c1ba1ea7bde9db27bcb59607bbae9527baff10b7ba3e8ac7b8b5d6c7b6688e07b506fd77b461abc7aed0da57adb959e7ad9fbc27ad601e67abdbfc77a68fed37a68e2b57a4ed0b27a4229387a2ae7427a2360f27a134c4a7a0b477f79b2caed795943e0794e7baa7949684479284dd679268462
  | 6, 21 => 0x86a1724d869b3f7086876f318663bcba865c6339862573568602c54d85f0d38385b73f7485ab018f85850d46856dc0b78556609f85501bf7852a7c478522169284de057c84c67b8d84c5bcaa8480a3ca8472cb3983ff3c1183d8b5b283ab68de83a82ed68383750b837afb38834534f08303489c82ed9a3b82cc691e82bcaec58249247e823cea45823124e4822a830282137aee820e95148204658181f16fa481e25f9e81d8046e81bcd756818a2f988180a3e8817b0ff2816493d98151f4be81502083814a0f6b812df404811ab0d681073200810420e3810252a180e1e2e0807b91a080538a1c802fef3c80245e7f801d70c18006dffd7ffb8d127feb15de
  | 6, 22 => 0x8c1199e38c0fe4ea8bead2528be4cc038bd8a8a68bd521648bc394208bacf8b48b84ab8c8b6f303a8b68dee98b4ef5728b4d8a9e8b2d67068ad2158a8acfe98f8aceb8458ab6b6768aafbc5e8a9f60008a9f430f8a55f7478a4625538a43b2008a408c358a37eba78a34cc3c8a343b478a23defe8a05310a8a02240289f0df6589bd03a789bb34228997b6c889963fa28951dcdc8941eb67893dff18892a7a668926020a89139c8c8905058a89039cbd88fd16b988bf4757889ecc3d887ea62e88751742883135b588036d4d87d8f18987d58b1487d1552287a2f95b87848a61877e1b0087659d588762c3e28752edfc86e3004086c133b986b8da3f86a94c62
  | 6, 23 => 0x93caa3a393b60d1d93989ec493412b54932225f39304df6092e2e0e592e04242929b8a4a927d8a189279eef7925650e19256192991ee285191de789591cbeb609173a419916dcdb6916c85bd9146b2d4913563009118fa6790eb91b890a9c5df909dd7ea909cc53a909c2ce9904fc08c900b01e5900a2c4e9001bed48fb2ad108f3f80fb8f293e258f21860d8eda1d388ed5ab748e8b1d568e89fa008e52a21b8e3d7cb68e38ef228e289d6d8e04e0f38dd3372e8dce9b868db253fc8d8a24218d73380f8d40dfab8d3921af8d0e14fb8cf5ae908cc9f20c8cc1c2728ca8917b8c9eb9a98c9a1bf18c77e49d8c5613e28c34adfe8c2210848c14c4578c12e91f
  | 6, 24 => 0x999a9cbd999343489989772399454893993dc5af993da50c992db4d9992a803b9910a1f198ff27d998fa57c198f0281198e8429298d6cbb498c5d9dc98bf8ca998b9cb4a98adbc7598a08e68986b3908986b1d18983672419813d6c797ecfdc397c309d5979f7eae9799b0bb976c164d9750f7ba9746dd6497348d9e972bb04c970fbc65970d776e96e8a2e296e2ec7c96e161c296bc75a696ac916196aa607796a6fb6a966bc4d59653a0bb963d6fc295f5831195f0f0f495e4b40f95c6ffa795a07ec5958f6af2958f34ab954fc74a95215002951aef4894e39bf694dd9d5394c489d294bd933894b5efb1949ee1f0949979b294455f03942e04ef941b522a
  | 6, 25 => 0x9fd7adf39fc88b0f9fb6d0a99fae21f39fa9b1759fa0f1b69f5d63209f399f979f0c3b679ecda2029eadb3cb9e9917779e91d8b29e5b999e9e329bb59e2ac3bd9e105a449e0de6089e0d93db9de6a8149dcdf4549dc57b0a9db35b619d86dd349d7189899d69bf6e9d57ca529d4d8f379d3204329d27d37d9d0eb9269d0d29209ce595d49ce4288c9cd6882f9cd41ef69cc5f8c49c8bb0799c888f039c7cad2e9c6b4ba29c1938909be1daf39bdd201e9bcdf1409bc1c8f49bacf1569b9f5d679b8a61f49b7a591d9b77b64a9b5ae3819b55b7d49b0498569af175289af0e7549ac4db569abb05869aae3c939a8126c59a65cb4a9a3f85aa99c2fb3c99a54ddc
  | 6, 26 => 0xa6b296d1a67428c6a65f6e00a659f891a64b7abba6257e60a6082834a6000cd8a5d59cc1a5bf7563a5a745dfa59e4e2ea58c2fe5a568b28ba563bd27a55f6d3aa541ae18a50d217ca5010919a4d65e63a4b97d01a4977c21a495d160a487a07aa4470ef7a42759f1a420e63fa41a6d4fa3ee8a18a3e855aea3e48480a3bda3d4a3a686d7a37fac28a37243b5a36816dea330ebeda3156597a314574ea2f3a50aa2db35a4a2be4320a2b25658a2a758faa2869209a27728a4a233b749a2209275a1f9fb9ea1f50e6fa1de7d3ba1c4a38da19aaeeda145a79aa11f9084a11365d4a0f9272fa0eb3b20a0accc04a0977373a06bd7d8a027e6b79ff568ce9ff3a074
  | 6, 27 => 0xac054cbfabfb13beabf98d2dabb3858daba8b76eab9012d6ab87a4c7ab8006afab59f5f3ab518f67ab512a96ab3d4125aafbde21aaf71750aaf6fc74aacabcc1aaa492c5aa8f4c2eaa848fd7aa652c20aa60688daa464eddaa0e7879aa005c60a9fc634aa9f67914a9d5dcb6a9b706a4a96fda97a95037b6a93f27a5a91e7c5ba90e732da8f9c56ba8e73a75a8e2a209a8db2695a8cec452a8c52d0da8b42ac1a892be35a8640d78a8549e0aa851f849a835d8cba823e441a8164581a80c427fa7ff8f19a7e5cfe1a7db9f2ca7cc665ea7b173aba7ab6a4ca79d4384a7996183a787eaa5a75b7b52a750faada74d65bfa7402bfda73cde84a72b278ea6ffef6c
  | 6, 28 => 0xb248a6f9b221adaeb20bdbfeb1e48184b1cfcb33b19d27c1b1717a88b169a0c1b15e4747b1563b22b14dfdf1b11c7d80b104dc88b102af55b0febbf4b0b497b9b097e2feb0668a2eb062755bb05ee0eeb034a839b0306cc9b018361baf8a52bfaf85f943af7a2840af30a43eaf25881faf21f978af2020e7aedb63fdaed0c42aaeb42189ae966fb7ae962dd4ae8418a5ae6c860dae4b5bc5ae1be28dae09cb05adfa6a99adef3cafadda56f9adb9769bad9adac9ad9546d3ad7ecabaad54fc4fad4e9811ad4d82f6ad1f364ead109a90ad0168b2acffce0dacf73a6bacd4eb97aca56b71ac6dc0fdac635487ac515e29ac2116deac1fbb3aac1ee57fac1e24fa
  | 6, 29 => 0xb88eca9db85227efb84c57c0b843a17cb83c4765b7fea5c9b7dd3665b7a9e9b2b79f8e82b79cf170b75b5db7b7331a79b72d87c6b6dc2425b6d1a035b6b996e1b6a46224b69a1786b6730156b65ac316b656a56fb6522288b63889d3b626eda6b625d094b610816db5f7cdbdb5f69179b5e1d4c6b5b1ca26b56b9880b52dd36db52c96beb5234b8ab5005bf3b4faf66db4e777e9b4e52d70b4c7c63eb4995e1cb4717b1bb46a9230b43b004eb4218f70b40686c5b3efc1f5b3ece837b3e48b38b3dad92ab3d2fd2bb3b2d4dcb37fd439b347fc80b324432ab317d927b31467edb2fcac0fb2f51681b2f0e612b2ded0e3b2c1e4b5b2b25d85b27df39bb278f906
  | 6, 30 => 0xbef7a065becbe1cebec0f321bebae3ebbeaf6c14be9b5de4be924477be921818be7e781cbe5d603ebe12e7e0bdf8ab5dbde62241bdcaf761bdc60a32bdb0e0cfbda274f2bd98df36bd880497bd7dd406bd4c104fbd2a4df6bd0703b0bcde0249bcbc36e3bcaa8a54bca4ed06bc24632fbc15134cbbf1f28cbbd0492fbbb42cbebbb287a3bb9986d2bb612afbbb42aa06bb3c566fbae9bc66bae5d524bab2167bbaae69eeba9e9dc5ba588f2fba57b397ba3dfd29ba37939aba0c625bba05fa9ab9fa258ab9f6c2c1b9f56a07b9e7433fb9d5aae3b98e44a3b98aedf5b98a0a69b985009db9844959b97d6167b96f0ac6b96295d8b9425d05b932b118b91a9cf9
  | 6, 31 => 0xc4bc25a3c49b647ac4847faec46f53dbc46a5374c4661f02c4518414c441733ec4152159c40fe095c3da31d1c3d08adcc3cd08a0c3cc50d2c3c9388ac3c6cd88c38d12cec37baec3c3611445c345e72dc320f7ddc31f4212c31a444ac2ddb837c2d9305ac2aff8f4c2a7d97cc29b2c4ec2894c86c2638facc238e1ddc2125477c1ec0d1dc1b25c66c18fefd4c16fcc02c15d307dc133206bc12563b8c0fbdbdec0dab955c0d48207c0bda2e7c0afad7bc0ab8db8c0a1af4ac09f887ac095a075c0734fb0c066cd23c055307cc01c0cb1bfeb6912bfe4da84bfe19f1cbfccd538bfbf85dbbfaeb643bfa500d9bf7e2e03bf67b4dfbf5f40dcbf53fa4dbf3be04c
  | 6, 32 => 0xca3be544c9bf24a8c9a7bdd0c9a03ac0c98be9b8c987905fc965f56fc93e3c83c917ea96c90d9a38c908b568c905d567c8f208cfc8e1bb57c8bc95dac8ac770cc8a74d9ec8a5e75ac881a544c87499ccc84e35cbc849636fc841ea16c818afc8c80b7e56c80ae1d5c7fbc9e1c7b99448c791691ac78bd524c775590bc762af4ec756fa31c7502f59c72af1b6c70e3ce8c707f1f0c6d1da9fc6d09d64c66da397c6644f4ec63230c8c62e8af3c62d303cc61d720cc60f0006c60c3c7fc5fbdb10c5e6a6bcc5e40ca4c5d05ce5c5c83f0ac5c537f8c5bad5c6c5aecc9bc5a3ae04c577adecc53d8c08c520e417c5195ebac4ffdb04c4eb5f49c4e010bdc4c7f356
  | 6, 33 => 0xd104d134d104c6bfd0fd9281d0dc4432d0d157b6d0b02532d0a87f1fd0a75ff9d0a61bdcd08351f3d080c886d06145d8d0515167d048b0d9d039dc49d0338b5fcffd0b6dcff45cc6cfce53a7cfc0bdb8cfa84690cf99e309cf8a4c08cf7af00acf3b839ecf2461becf054fc3cef53eedcef20a4fcec1e1d5ceb0e50bceb0d1b8ce73e003ce6d856ace68187cce51b5a5ce46da03ce3e9c92cde7f0d8cdc2df21cdbdb488cdab2ab6cd5ba52bcd39c765ccfc1636cccd4d7cccb19334cc7481eccc5cbf43cc23c878cc1faa9ecbce4914cb8cd648cb7f9debcb7f938bcb6746bbcb56f506cb36eb97cace10a4caafa204caac5fc0ca8c13e6ca851d4cca4ba262
  | 6, 34 => 0xd8536ba0d82e0c5fd7f069ddd7e95d1fd7dcb092d7cc36ffd7c2ee4fd7c0fb30d7a900cdd7a6bacdd78c2da1d77e92e8d7706210d7383b98d733c09ad70574bbd6b1af07d6927b3bd658d7d4d6298af2d628af5ad6287913d6169a2bd605234dd5dc1de8d5cd1e4bd5c7386bd57e704ed5710815d55f4066d557b959d5367c11d522c7eed51358c8d4f1616ed4e8ad65d4d4a37dd463e80bd45db04cd420e3e7d40006c2d3e2f7bed3cd4ec9d3ae3228d38d051ed3849c4bd37ae575d324b910d2ef5d91d2ebaf05d2cfec73d2cdfc7ad2ad1fe8d29f3037d24569e3d232d5b6d20ac5e0d2098596d1f0a4f2d192e7add192dde6d17462e7d14ad5b7d13f8310
  | 6, 35 => 0xde348b6fde26f9f0de206dd3de1cd909ddfd62dfddb8521adda32940dd8f6551dd80eb52dd60eb97dd5822a9dd5423e4dd38391bdd091a9bdcf9a1bfdcf65f7bdcf4c96cdcd65ffedcbcbfbbdc8d77f3dc527630dc3ce2dcdbf13f38dbdb78dedbc05c35dbb42580dbb410f6db8ab990db657eb1db4c0b13db4694c0db414ac4db303c9fdaefee2bdace586adacc043bdac6b4e3dabe9987daad04adda8bdfaeda5be813da548d51da36196eda32d2e1da270f2eda0991aed9f8bd70d9f4505dd9df6eb4d9db68d5d9da3565d9d82d6dd9d45671d975dc3dd975ad84d9530fb2d94d0915d94700ddd93e1f22d92ad937d9042bbcd87c3083d8563c3ad8537c37
  | 6, 36 => 0xe42e4705e42db610e41ed0a4e40ae089e3dbdd98e3be9f8ae3acf8bce3a69662e32707bae326a8b6e29c75abe28681c5e283dc04e264110ee25dc2ede25ccc7ce23e5c81e238ee61e2354b11e22ade9be20c0fa5e1e8a0f2e1dd4e07e1cf273fe1b02299e19e6bc5e190cff6e157dfcde13447bae0dc44c2e0cc43bce0cc0659e0b58bcbe0a6e0ede0a44089e0a36057e053340ae037df4fe020d30ae0177952dfe0dc58dfa99b76df9bb28ddf9a3c55df8afce8df818e29df4e8ae1df321008df1cc3aadf16e2f0df0fed0bdf0dcb2cdee5f34bded69f0eded67ef9ded435eedebe81a7debb51e1de9ee2e2de9ad4b5de971f2bde7e1636de5a4849de39e6aa
  | 6, 37 => 0xeb896c37eb7e2badeb60b339eaaba4d4ea9aeb45ea95a7b2ea7406aeea63e63cea57d429ea35c97bea2fc04bea211487e9e52e42e9bab27ee9913a99e990715ae9899d33e97dc055e97bd03ce9717e5be9475e4de926e1aae919ed6ee90d47b8e8dfde78e8b5fc60e8982e9be8837d25e8693026e85f04a5e8457dafe7ea8010e7cb4b19e7b08ef1e7aeed57e79307a4e7827e65e75f56bee740dbbfe73db3d3e73055b6e71c0733e6bd360de6869c9be68341e4e6676291e6574a84e61c9e25e610f9a2e608eb82e5efe1c4e5d8611de5a9c9c7e5566fade54e83b7e54bdee2e52d8076e528fb0be4de95fbe4ae2a13e4941a3ee478ed26e4784961e432f9a3
  | 6, 38 => 0xf0ccadb9f0b9db06f0a01b43f09d89fff09bb9d0f0848a55f06afe26f058d161f02704c5f0204a37f01f3dabf00d287ceff74a55efe3ade1efe1ec3aefd9c29defb05913ef7131beef59bdf7ef39534cef1d5d0def12d91deeefd5f0eeec7cedeebd7ed6ee9fcee0ee9ef83dee7e204aee750a47ee333cbbee177238ee166ef3ee075b1fee03d179edf0947dedec645eede2594dedcc9347edaa26b5ed98afd7ed698ceeed54efbeed4d574ced421d77ed2ec8baed2207d1ed10b49eecf4f036ecf3377becc9bbcdecbd7b82ec945826ec84edf8ec5b7e1fec523774ec47563dec2572f5ec06e3c7eba23452eb9f4f6aeb9708d0eb8fab93eb8d48c3eb8a9380
  | 6, 39 => 0xf7cc09e0f7aee06bf79dbb1df79c44e6f79a094ef7665bf7f74823d5f72fb610f71d06d6f7159ad8f6f995def6a1ebc0f69f542df694d068f6883bd9f6840644f67e0070f677b5cbf643c31ef6062c82f5d95b89f5aa9f47f5a92930f5930eb6f5744e06f56e3a2af55c0d02f5036a60f4f98a48f4f56812f4e82afcf4c6adedf4a915dcf490065ff47d9263f4544a90f44f93e0f42f9bebf42ca7bff4078e9ef4051e9bf39f0860f37132a9f365579cf35b291df354282df34e46b2f33ec361f25147f7f23ab475f2338662f22e9214f211e18cf2015edef1ef7f8af1e63184f1dc9d60f1c92560f1b97ca0f1766fedf13bc6f2f11a11e5f105962af0d9eccf
  | 6, 40 => 0xfda1a749fd811e5cfd6ebdc5fd59b9f1fd3ca476fcdfa76dfcb70d03fca63195fc6489cbfc495cb3fc015e63fbe88a88fbddde87fbcfd930fb8a11d5fb63ed29fb37e22dfb2fdbcffb25ccfefb1f86a4fb0f75cefb0c9d10fadd7173fab7d073faaa32e7faa79ad1faa5336bfa8f7d6afa79fa9dfa4df55efa4cf9fdfa483469fa43d1d3fa40e678fa2bc86ffa10ead9fa05e1f1f9f16996f9d66c4ff9c9b485f99d597df975dc0cf9677f7bf95958b3f95670f4f93e1e1ff9289e59f90d7141f906e46df905b447f8e2b95af8c3769ef8b75146f89ba828f890631ff88f43f9f885d502f86aae08f839e17ff82262e4f7fd9f15f7e613a2f7e59e44f7d8e8e5
  | 6, 41 => 0xffe67015ffb7a247ff766f6fff3eeff1ff380976ff34a24cff228d1dff0488a2ff034658fed4d303feb51ee1fe84a9ecfe6d716efe52269afe24fcc1fe0f6afbfdd9ab4efdc82b68
  | 7, 0 => 0x264c14692616333a243e54b4242e517f2371b0c92314e16022bc7a4a2277616a21c360112194e8c9212ac2e41f1124c81db20a241d9448981c8c6d131bd883b61bb76bd81af698e819898e1c19756bba18e4d82f17e3da93175bcd9e160fcc4615f49f2e158fceae15118c4414de6d0414b23fdf137fdc2e12a80b881255020711517b4b112d08c51095e27e0ffda3820f1082c50dff79080d066b980ca19b180bf0396e0bde243f0ba2fd1609c790d609bd6021097b22780969ab9a094cab3008e1b06108df91c30855e9bb075a67fa06fa6a96069e79f60639a9760628cfec060909e4058847cc057ad9f905616d1d049d523e0447b54c03eda5ec0144182d
  | 7, 1 => 0x45512d7b443e8d7142be05b7428384d8413b5f0540f974af40c3c81340a89afb407063f94058deb63ff40e363f84ea353f42ac8c3f144ed93eeadb903e8882fa3d3837b33d1f024d3c6da0a33c62f9e53c08d0233bb9ee623b576e793b28c1d238551ee1384fac783815205b380f406737bdd50337ba67653752c90a37397a4e369b9063365ed8e43645a90035fb084335067a0533ec86d53321440532dabc3132cc106d321432e1316976a1315275c3312d15c830d6ffe23059e93d2ffa94c52f9f757d2f3d66202ece6e812e016b932d7d106b2d183feb2c66de412c267a9e2ba0e59d2b3f99ab2a8e380129116a512835f8ce282fd15627f7ce2326cd203e
  | 7, 2 => 0x6b4aab856b2fc32c6b0cda836a9a7a286a6fe81768f4ceb268cf3d3667d2fe1a67af9bf867219c706716144b66e558d166d2bf906451e801638da07f638866ec637a6c0262674b94624070e56199633c5f507eba5ec168625cee5e055cd99eb85c83587a5ad8f3495929e4ca58da824558bf552d58a11c4f585976c0583c4bcf58310c38578aea2556115ce055e94f9355ae3e4a54ce01505494817d5406ddd253e31fd351eabfb350cb257850ae33c7502e92735014fdb04fd121974f66dc0f4eccc6904e33f8694caa10e14c7768a74c178a704b82ce114ae581bd4a08bc2349ad0c0e49692ff548f8b06447e3055c461007fa460f770545dc8d81456c5a93
  | 7, 3 => 0x8a2530878945e20989202c7387fdaa9c870a39e186db63a786b488f886a94c6285850d46855cdd6b853d32d184546d54837dbab68355181c832394b5826826e882035668819395d9816ad54981607a198151f4be80538a1c804e88cc80415ac07ffebd7f7fec20777f380d357df55b907dd631057cf4cfdc7c8fff5c7c7d61477c1933297bde9db27b86ccb67b34c34d7b00d6f1794e7baa78fd1a2077af344e777a736e7620d9db759fbe6d74b7e80b7436c2fc74126c6673d43186726164867234d19e71f6c46271c84d1a71bd70cc7199248070aa25dc7047c66a6fb56d036e5434c46d6cc8776d13ab906cee0d7a6ce534486ccdcd166bf371d96b6a5fa7
  | 7, 4 => 0xac6dc0fdac3f49b5ab087c5aab05233caa738359aa5c1919aa585641aa0e7879a8d480a0a892be35a86fb020a848e060a7be4e76a71ff135a568b28ba53a3b43a4ddf391a3f167cea3a686d7a38c974ea30461a0a2db35a4a16a22aba0b0688b9dfb7ec59db35b619d85706a9d84e4199d0893a99c21b0549befbffb9b6bd24e9b0231099a099c7098cbe07998c5d9dc983672419774e46f963188df9587ce599560f3aa94d83cf593e75aab934b6f319213db80920c23b3915af28d90253ae58f977ff88f6d2d8d8f3ecf978ed9ff178ebfa1028eb098a68e7b60388e289d6d8db76d598d9cd6c78d4355498bed52b38acfe98f8aafbc5e8a37eba78a2872cb
  | 7, 5 => 0xd34df61bd2ad1fe8d243fd19d134b39dd048b0d9cfc0bdb8cf924670cf423319cf0cd2a7cef53eedcec1e1d5ceafcca6cea5639bcd6708c2cc6d2730cc33711ecc0856b0cb56f506cb17515ecaa52767ca851d4cc9c5acbcc8a5e75ac6644f4ec660f9f5c6174aa0c5bbd83fc4efad0fc2ce5cd8c1e0c77ec1d923f7c13068fdc095c867bf5f40dcbec4a0cdbd5bebfebd1a7810bcaa8a54bc6664cebbd776b4b9fbbf80b9e02942b9c6c625b942854cb8b5244fb817ab25b7a9e9b2b784616ab751b9acb73e4428b726b397b6c1e317b6522288b623ab40b610816db4d26842b469ededb37837a0b2fcac0fb2b3e83fafab1719ae962dd4adb9fa1cad1d1118
  | 7, 6 => 0xf3adac55f34f8eabf1ebed43f01f3dabee8098a7edb8d4bbed387f54ed329c60ed2fdec6ed04d362eccb0e46ec8120f5ec4c3155ec224d2aec19ac9ceb9f369feaf55d81e9f8bff7e9b74c09e96d180ee9475e4de8d5bbe9e874b84be8457dafe78a70b2e6bc1dcde5926511e36264dde35cd0e7e34b7d3be34654cee2e6acbbe2354b11e1e8a0f2e1ccd6d3e14790c3df2a736fdf16e2f0dee86ba8deaec489deaa2c1dde5a4849ddfd62dfdd60eb97dc9e6a1edc466ec9dbed0874dbe19e49db303c9fda56ce15d8de0600d88393c4d8310eedd628af5ad5fa3812d4fed372d4bc95c9d4ab1eebd491179fd42c471fd42323b2d3975d0cd3887c6dd37ae575
  | 7, 7 => 0xffba396cff78601fff45136cfe6d716efc9b85adfc1c99c2fbf2f866fb6b3818fae0e8cefaa79ad1fa8f7d6af90d7141f7ce6880f7ccf55ef69f542df697b0a6f670dce5f5ac6498f5a92930
  | 8, 0 => 0xec19ac9ce2354b11db303c9fd37ae575a7be4e76a2db35a4578aea253f42ac8c2c66de4114de6d040bf0396e058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x826010180000000014006010040641214c030400120209010000603880c000000000600048c9203000820510180000000020002081c40600410c92030019207101800000000180080192406003404120242824209820009130080c000101c40641340853040018005101800c532480c000000000e412140e304000824010180000000000820910a60800000000010008264901000c400880d0a6808260800144c0203
  | 1 => 0x20000602880c0028804406003244120200180051020009131080c006808240800324022030010a2090200012324808002081c408001040a202000820710100000104424000501c40600000c910500188051018008003880c006281c40641324853040010260101800c420080c006098040600104062030012007101800c930080c826890a608003244120300080011010000002841c0020004406851040e304
  | 2 => 0x608818004110080c000301c40400324022020008201102000c9018808000000000400240052020002460101800d100880c002080c404003040e2030020a64901000c500880c000801c40600104022020002420901000d0214810004000c406000080a2030000403101800d1214810004801c40400000411030019203102000000000240008014406000280e2040000003081800c9314808006480c4060014402202
  | 3 => 0x122601010000603881000400044060020402203001a0429018009100880c002081440800048852040020a64901800c5324808006890040600304c02040000403101000d0014808006498a40600214022032090a609820010132480c006000c40600304c02020000007082000c921481000681024060030002203000220710200041214810000301440400000c010400024209020000003840c0000180206000000000a
  | 4 => 0x10810008030080c00609004060000041102001a2209010009110480800209884051410485304000004288180002028810002099240800244c42020010a031018005003880c004281c40800204c92030019207101000d0008810000018a206000080e2020010a6490180002038810006281c40800324c020200082201010000a03880800649824040000002103000002008180085008810006810a404000400e202
  | 5 => 0x8260101000c100880c002099240600324022040000c0110100000038408004298040800324c12030019264101000002344140042814408000080a20200000400838008503880c006298840600300062040000040081800c0038810008099240400144022040008260901000d010480c006081440600000c41030000403102000d1008808006080c406853444130400182649018004100880c000301440800000c9102
  | 6 => 0x18205101000c5008808000001420400000411040000064881800c501880c0062804408000280220400000200810008103880c0080192404001048120220a024298210500214c10004080c406412140230400000010838000020440c006481c40800314802030018a05102000c502880c000001420600104c0204000000308380091038810002881c4080001802204001920510110485204c1000280044060034005204
  | 7 => 0x1800110100000320410006080c408000400e20400000608810000032040800001922080032485202001220710180101214810008010a408002040e2040018005101000c1008808006001c40400204062020010a0110100000204408000000c20400244022020000042881000002044100000182208000000510400000010820000031441000000142080020441204000006008100000214410000000c20800000c5102
  | 8 => 0x18220901000c10088100062814404003140e20200102031020001103880c006000c40400324812020000004882000d1104810004881c404000440e202001820710200081008808006001c40600324852030018205102000c1018808006800440400000801020000062081000c110481000688044080032481203001020710100091008810002881c40600000801040010a609020008110480800488824080020402204
  | 9 => 0xc103880800680044060030002204000000288100051038808004281c4040021481204
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x184822040803c1c0606830080b0501012040201808080201c0c01008140801018080200
  | 4, 1 => 0x786408090e06c32010c810320a0201822040d01c32190182030040305c02060b0542813
  | 4, 2 => 0x128180816120144601110101e01020241c0410848401d0f8782c090b8100819020740815
  | 4, 3 => 0x2018180812010080f1300402100b0043a06070100a08060703e0a008104e060c8100826
  | 4, 4 => 0x6010080c048981e25158805404078040808090100812020100a04078200c04020a41028
  | 4, 5 => 0x83002340b0182433078c8620404804240c030c4120c028c0021b178105c2d160102c04
  | 4, 6 => 0x19018180812020101e16008101006
  | 5, 0 => 0x199208e462286c240408910644321104800e1f8f8603d08034783b1d0e470371b02c1435
  | 5, 1 => 0x1494ca4511f84c26501a93c644e048102c41268e00014198584c1a08048984b068c09449
  | 5, 2 => 0x59706e362d92008182b0c41c5a27118b21102010163e2c010084b0b15cac061b954a812
  | 5, 3 => 0x268d88c0d2b194246402038c61e05048c41902184c00d020cc621a20874be0e1a898bc5d
  | 5, 4 => 0x26018240a0d9acb42d30198d4692c8102c183419c080e030a498292b074100e0c8d0cc0d
  | 5, 5 => 0x804808382309ce44f178fca2040d1c4083f3800c1c36378c43c38231b8246d361100816
  | 5, 6 => 0x1305444780484cee3e2e1d8ea291f8c44c61231d062120f1885c37399b41c1e180440804
  | 5, 7 => 0x2b18c0c3935810241d0b858567b0c8482c7b0d8380c6b3d1541a1927024f2190c86c8816
  | 5, 8 => 0x505884411c0e008820b0650269400489666131fc167e0d848341034048fa0422134527c
  | 5, 9 => 0x2058086d020590e11431b04c4e33144c6661b82c8c2b3a0d50a84418f8d031399981212
  | 5, 10 => 0xc144701345818b416038102c0c06918324b02064963c452246831230b832882e0244c09
  | 5, 11 => 0xe1c4668f0c918085a470189288368651a06188641a8c3d8341004090242006020cc9e12
  | 5, 12 => 0x90592834499052438048341c880d130985c0ca2052081809860262d244681003049208a
  | 5, 13 => 0x3d0642c26472400804080e0324c1f25ce2791f8b88c86440109246072582404132541649
  | 5, 14 => 0x680cb20b008fd149c068100c7e1c80432271c16822044d8107e9a1b10424992913d3046
  | 5, 15 => 0x4f930101e2c824323514a2032310d220246e090dc2a390c83d3c262b8581e881c0782c9d
  | 5, 16 => 0x47a29461007058961928924b2412b0382c13070dcaa0e230788c17031b544a1501042441
  | 5, 17 => 0xb1688c3133118e271090380c04048fcda7d01810b2043d1b8261952a901c660f018101d
  | 5, 18 => 0x3698142040d018fe04188641a0430011228a3f01008262d0e11846020600641030e4f4a6
  | 5, 19 => 0x4503830161f048148454018d0295387896362a0dc9239020108c19328dc0c04330e8fe38
  | 5, 20 => 0xe8c81c062096416462b1d4268828aa49e18098fc2439020448c5627010f6060b1740c39
  | 5, 21 => 0x248901a0c0c0e44c043d06408163e8488c373f0a44c86230108c12300980a411a810704b
  | 5, 22 => 0xc8541e4618050201248898084f3314c081305810b27f5510402460f2a8c66c148408004
  | 5, 23 => 0x1f9083604019a10404081040c3f0c9a0086d2d0355886020e86aab388103606089300c12
  | 5, 24 => 0x230e02219070455a57018600c39021310c06049b80c26430491e490912c0c244d05c2028
  | 5, 25 => 0x3d825543f42114a27400ac5600f2da44221257864368535860ac7f148e82484018115c60
  | 5, 26 => 0x221806391cacc3c190591030aa0d134ba300f810bc040217832b20983472031f8645281
  | 5, 27 => 0x2b1880833130d41c12231840803020107865078982c2502130ec381b9707066440044ea2
  | 5, 28 => 0x1a24432042a8641e091f8487009198100c19092e0701220add6c370500424045a879681b
  | 5, 29 => 0x1018c1c12229897241089d8680d09040124e020402c120f0648a4b058e07e4b028b82257
  | 5, 30 => 0x5e8101c420204978112e8187e291c01088190b01176121c0fd7446461d4081301864e659
  | 5, 31 => 0x3c8983471089e8ac6547a3c1c88332713e11019b0d0a728a2168160f19858b15f064f456
  | 5, 32 => 0x2684c6649138f8d0431c1fc0c4604a88b8063309cc01e2d0e468125f8cc746601810d604
  | 5, 33 => 0x29b46a840c9d408163b860321b021a48c320716510410c27824046101420340f30518c0
  | 5, 34 => 0x2b1180e7a04a8d88182c9e87c5c301440846191180804180181c1b208a470c3020987e16
  | 5, 35 => 0x3306ce6263a848ee260204d1e840904ce0c5099156e3036044da8a2f0b86641550111e82
  | 5, 36 => 0x268e0fa191f82824711f84c8c06389a42444131a08c19278104e8a0b0649a27018d824c6
  | 5, 37 => 0x14a082219031e0081818144fc124b0e424090b2c03c691101024336382c5a664a0e88c84
  | 5, 38 => 0x33010203f180cd04262882c703625119322e1f849948f45324f65a080588a3f640906406
  | 5, 39 => 0x5686036193caa8681203218f026232c48c4f0211008181b87408151b98c244b0c8b808a1
  | 5, 40 => 0x21183226312bc3431360043c062584154c538918661702078f204208101c73138142412
  | 5, 41 => 0x68f8a0130206572272d06cc0340c1447e27458e00841050c0b80f030c1966b181e82404
  | 5, 42 => 0x3b8d43206171e03a5c049ac6832030d40829231040c91219703059090dc08190d0581ccc
  | 5, 43 => 0x83341c10130ed623c3306096120915558040b11824041d11470600221022101e1f87c4c
  | 5, 44 => 0xc970246d3f0991e04090140c1333158ba4f1b858f41e2d810620e440e51e6c13010241a
  | 5, 45 => 0x2168080e2684c4e3631954243013848b8041c0e0ac370700c7e0e1c8fc2c7d3d228e888
  | 5, 46 => 0x9010680809015224c020646e0a0d848a216348580806169a03a12330cce27e57078c218
  | 5, 47 => 0x14904082e3182c6c460705834551326c9c300b144b23c033380cca02138a43820964620d
  | 5, 48 => 0x20998d0193e9984e4f090603271240304e1603244cc192e09824193a840ac1e021b43c16
  | 5, 49 => 0xb1ad701d280e8e29113028fa0a1f84c20121cad19e4e130681a5e0e8583c1206a215496
  | 5, 50 => 0x440c4cc331cb4c608c1a8102c8f090dcf44d090fc083e09b49a2d02632064664607c6e4f
  | 5, 51 => 0x92c8c2b44182c9e320ca28da0e00811a84b389247013080496c040b1a48ca70900c1256
  | 5, 52 => 0x130b806166b8dc14100c0c482d6369a03c125d11562461494422326892daa340b1e48cc1
  | 5, 53 => 0x2489c08633f9d0260e2b898b239259702c2625994724f068fc4caa1c098721d6c8640cd8
  | 5, 54 => 0xd0112206180781646632f434554e1c4cc300c165b4196b0103656201981a8d248380604
  | 5, 55 => 0x4c08228ec71389b51e26282210441020d87213
  | 6, 0 => 0x132708c1e3092140972c8107e3f0c9e0249c6e27dbcdd46a707e46022112cdc0b1852adb
  | 6, 1 => 0xf18408840c8588c38230d8086b310113ee00cafcb296311ad586b2f868c4dc019659edf
  | 6, 2 => 0x804832841f2119262719cc328413b89749c1f84908840d010906150385b619033710846
  | 6, 3 => 0x2fa3c8ce5030d8c4970c9847eba30b8d14e109210badb30ae882db21b6d9cc90f391c491
  | 6, 4 => 0x2194907e6e865b6192197cc4610490dd284023a19219501dd92e10932432e741b99ba1e
  | 6, 5 => 0x3d1893ea02cba4d6124e01086ba423387e5942011401921848e61b451887e4332281669c
  | 6, 6 => 0x713b13e121f87832161fb815ea018811d6ea0ca7c80a022270663f020fc08046d90d7462
  | 6, 7 => 0xc865381e2336d08c90f2813e1b359646c310f1cc123f0f27c3c9c35aa0f0460c964c213
  | 6, 8 => 0x4f964846204b9d3e1e21189dae56e8253e1231010c06273bb5b66230b888caf35839cadb
  | 6, 9 => 0x50280b2a71981886c916bbd74616e04910e2422e8e2ee32164fe04312e90cdb35b6dcea0
  | 6, 10 => 0x35b75c2e348a10b2e63c3895e843f919b6c91f810321642165c484670108cc91f989ca59
  | 6, 11 => 0x76a11e043360e0d6840933508db031a19cdb2190c8c1242065949f3127192ac67058f243
  | 6, 12 => 0x6e17d086120a1008490cb99b804308407e460f010d6590918108332187906160910d103f
  | 6, 13 => 0xc064904e1bb9db6a01a375c4484f989e2124f864d68f21a707e48420489e646e36cc246
  | 6, 14 => 0x1c965d4e731118c4ba790cdccdb2410cc2060c865c46b21b9c08191fa707edb2d1e8d646
  | 6, 15 => 0xf188326209078083f0b165b6634236c0862093d1926279a340caf769884c311aa808c62
  | 6, 16 => 0x927108c95d048320e09bd5a21273a089619231ad3e3f0db80c05a0c9ac7cdd758654034
  | 6, 17 => 0x2ca111aa80f17cd6a02c91992ce4f8d140e24bb253804030fdee627b10dc2db30b25b812
  | 6, 18 => 0x6da10a25c023e0c09c09049b63f0c864b2735d20cc4590cb6d38615d0fd0459090490862
  | 6, 19 => 0xf0641a486ea19da120ca5cbadd18810c23f0f210c4106db247829049ac3c590217c123f
  | 6, 20 => 0x7711908731f964d6e3728347e047509c0816090643226031ac249c500e4323f6b0652c74
  | 6, 21 => 0x57b9d18487d235f2465011808160b060d6042c8e0c2041bb70d684219d15e4c0f0792c19
  | 6, 22 => 0x1f8687e192310d080435879f86242a10be1242370661221025da6171221b6fb0c9214012
  | 6, 23 => 0x70aa0a4434f965b6611a0d5b6590927cc443030598a04310642c846e2d13e7132211088a
  | 6, 24 => 0x312710c434d9648c9f0236d08a0309095e462310d9c432c904fedb070f9ca9c0c990868a
  | 6, 25 => 0x916480460839db6bc7c849b63f77119401602118321e2c8fd2e642c8fc86464e1441c9c
  | 6, 26 => 0x24079c69c0904890fe230189e460227c3ce33fb9cb25a23280c219310643cfd023807e97
  | 6, 27 => 0x242e832db5784c626135a8192193110cc2ff31234be5902035b6e72e10cc4ed5d11824fb
  | 6, 28 => 0x2616db84602211b84f09a10c4620b27cbe8628059ba46090fd742630338b2622c84820e7
  | 6, 29 => 0x57a11dcdb64ae82d015d0fc3c610b1881c5923185b8e564c01c6624e21008040c96d0819
  | 6, 30 => 0x7284a04840f1acc2af1c23c328d738408c912306508c97121140091fa11d29709371c6dd
  | 6, 31 => 0x218103cfb6d9c52e7a31065b64374b6dc4b230864c2644236c3c8327ae886190b118729c
  | 6, 32 => 0x23281081e0f2713e8c819802c164f91888326d87908462ca119cdb738480ce56db6d089c
  | 6, 33 => 0x9010b2fa090793848218c1b659828488c627c9ad926101a10089f0d1c50837030490904
  | 6, 34 => 0x1f98908620490df46b1f2113e7c21918c2611f864c2612c931381e310fc7e615d2303c1e
  | 6, 35 => 0x73ae87e6231019b8291f865daed308648412769ac32dc0cad006190c810c49f500783c16
  | 6, 36 => 0x6e0683cc9313eddadb3007960ce1307824c71fb6c24886484c86a00ca311a3f468490c40
  | 6, 37 => 0x35919b8db1f8fc96041c8f5b6620cb947e56739fd40db230f12c1e311acfc9c64b88b226
  | 6, 38 => 0x6da0c66482c8f9ce3f091846ce542389186c2c865081b1f811b69c76b247eba6d849cedb
  | 6, 39 => 0x27ad140370225ddad76da0c72db50b25ce4271040330671191b6973307832124bb5d3884
  | 6, 40 => 0x452809c6b0c90c08a16db6c86593a0488cdb0c989b8e7093ac8cdb73088c23f5d0483250
  | 6, 41 => 0x2f879966b0b0793edb2191808610904890ee04860861e090346ea0478fcd662468103cdb
  | 6, 42 => 0x214c250830ae43c041c05898e73f2ea0e19649643cce4f985c0190f1ad5e8d030c4c462
  | 6, 43 => 0x2cb98d67e30981baaf2c9847e4372b6c52db23039c2dc64ad0243f4897d3ee16da10c419
  | 6, 44 => 0x77048b861183383c9f2c8688c8441065089738848241247859dcf9091ae129f4f9842c43
  | 6, 45 => 0x422e8243f4210d9cdb0cab4e0033086432197cc28b2ba092715846449892eed0f1188661
  | 6, 46 => 0x82b07edc63b6d3e1e47a7032a07c9ac7e3f35b7408621f93dcee376b6c82610204a1612
  | 6, 47 => 0x48a10241e4e0788c3f503a55e6b0c86c8cba30855001e76825c6167db9dda4b2c9acb261
  | 6, 48 => 0x7136c86db092708c4874c31ba8d0b97d400635a11c484468648ce70f230c50c31118906b
  | 6, 49 => 0x929444b40932514840f2e93e0642199741246a453eba64965c6514e39c3cdb0b1199c13
  | 6, 50 => 0x25b6c3c795d231c42709024be5f309c48c466a8182c126d810c2db36a7024380236dcc19
  | 6, 51 => 0x70a80b2160f10dae29020101c6c0b211b8db421659c162185908dd502104e867292c1ce6
  | 6, 52 => 0x5d2e8330f03185b8e21fa207e84469ed110e23280c30d3086424b4500494004090104e11
  | 6, 53 => 0xc8cc129c6333db6843086a08a80f27c0d1021924d8463090c8cdb2a1850812021640861
  | 6, 54 => 0x3a27dce844faa5d68d73b8d506173866228d089ac1a561f988120d1a8119c192c9180c62
  | 6, 55 => 0x42064be1e090d592e7133e4f0461a3b4d6100c9187e3f2c905740b31320b2db748788c19
  | 6, 56 => 0x47a35bac92c87a2664020a5381653a7e24ed02165c60933010245c0b39c985f263707e16
  | 6, 57 => 0x1fb8938661ca0cd6190f01024e573964f2614e25db6fb7cb9c7e1e6dae8084e03450b419
  | 6, 58 => 0x6dbec243135bedb6464d164246b031703c04303240ce7331ac8c433111940db420494ea0
  | 6, 59 => 0x4fb6cc2fe421888cdb320dcb29c1c905b69f03339b6d90ca1008a16e865d2273c9843c4b
  | 6, 60 => 0x1a965b65f219910804022a1b65c0c90c248303188c4092e9ba2ae9033840c576e36c8c63
  | 6, 61 => 0x6e1183c043097c90466499430c74f918b2190f05944190c8fd406b0f16424e773848d661
  | 6, 62 => 0x6d84826a08b2e940dc3f36dc04346a342c3576ae8be0971a081a6431118b26131281b656
  | 6, 63 => 0x2337492e9312713e442ca807e195d0787ea0231182438540fcd6096dbac76401f8488659
  | 6, 64 => 0x218644c1e0c92938461f98408e5359a5c2db4e11df63656374b21e36191409f091891882
  | 6, 65 => 0xcae884ac02058d6ba75a803c976498890220927c0c843a12024160f060c21270a823117
  | 6, 66 => 0xc468b2ee6ebb508465d36d5c1e021ac32e11fa8174e20c919b89c0cc6538e12d07974db
  | 6, 67 => 0x503ec32480f281b6dd0f3382cbe1fb6cc27f0cc6c249f57a7c32120b104246b0c9640862
  | 6, 68 => 0x806538466e111f4127386540640b210329125a3432db2197dba12311892e59343242cba
  | 6, 69 => 0x711a8209c502bdce0472be4b2242ca8008590c32508194fb95086675125ba045d0663804
  | 6, 70 => 0x41a70b8196da1140620205a3c4f31371baba8eb8892132fa34d6ed2e91008db1c985c429
  | 6, 71 => 0xf398083f1fa7c1aa02c9888c3f0c989c4595d011f60d8fbb4e2640c84424104236cc68e
  | 6, 72 => 0x4e2e87e43232707e122cabc90094e06c241e18211401e0323c8c047109c7e191fb387e04
  | 6, 73 => 0x3117424840c8642ca01117cb8a830ba9cc6b901e2184c2cb24c4092310d929c701acc206
  | 6, 74 => 0x5d1ac90396e859cc63091e032af2f8647e1942078e6404e27140e70f2714019309843cdd
  | 6, 75 => 0x130108cf96e9740c125c2e8cc6109048b2a02301086461fb9d4e03183240c601f99192e7
  | 6, 76 => 0x23210be386e04870dc0b2813e641cb8db6a7202e92e6d018dcc4122338218125d3853e67
  | 6, 77 => 0xc8fc240414a115e79320d940db0c98554c92c98dc43f3299832f96e98832042cae82404
  | 6, 78 => 0x231c5dc631f9887e332c810c81920374b2886e0a5b6061cc85741973b8c243f3087908c9
  | 6, 79 => 0xca80b20991aa222e96d825d4594f9886c13502e892164f918c4db0b10db6197387a44cf
  | 6, 80 => 0x3218a4adb50189baed0f4908c6b3038c8cdb422100c8464919b6343110d3e976712024e1
  | 6, 81 => 0x76b8cd69f0f2e9c65f0f21020122302cbe8285a81509f450d51a193616538c967194b216
  | 6, 82 => 0xb5260c2080cfb2fa98244321990b20442011c404
  | 7, 0 => 0xc865403f770fdc0eb2c865f63f42211b88d0c991386177381d61971965b65975118be12
  | 7, 1 => 0xc9ac2c3f6d965c2dc4223538ba1fb70be1976810b21930b38c4040c8647e1909165d262
  | 7, 2 => 0x2f825cafb71064b2e230864c0ee308fc90622c8fc3259703acb2122c824123f2cb700819
  | 7, 3 => 0x2f8fc7e976d9ac2cce7486432190cba832ba7386432fb0cb6c32e573b814059713b8b259
  | 7, 4 => 0x77064329c1fa5dd6122ca707e592416574f902064b2ed2ca703c8d2cae890060cbb4d612
  | 7, 5 => 0xc9659c3f2ca10b23f0c8fc7e430cb8c8c3f0c964b2591f965b8fb2c864324631064b219
  | 7, 6 => 0xc86432190b2e87ee76db25ca6b0c819ce9c7139df2483127d745f5025dceed7c9647e19
  | 7, 7 => 0x2c965405f1f964b29c1f8fc32600f338c4190ca11b6640c9ac089c0c964b2196e8643264
  | 7, 8 => 0x4fb6cb2ba2c8652e592c8653e190cbec323f0c8fc3219648fc32192c964b23f0c964c43f
  | 7, 9 => 0x73be47e460f06508ba7339c7e431fa713e590cb99743f0f0fd3e1e0ca10328d64920b262
  | 7, 10 => 0x4ba81c43f2c964b2640ca81ba590c989b6c91f91832194223432e324280c41909374b261
  | 7, 11 => 0x7490c32096da7cb2196e9acb2191f8fc32190c864323f5d3393e3f0f10cc23f6da7c3219
  | 7, 12 => 0x1fb24323f71a111a3f0c8fc7e6204b8012eb2ca812e6074a7cb2844237032190ca707e19
  | 7, 13 => 0x2c8647ea030b71ccdb0ca103259750fc326b218fd40121fb707ee10c9adc6e12cb98b23f
  | 7, 14 => 0x3a82cce2c85812e204964b2e26d8240c9f0c965c462
  | 8, 0 => 0xc8fcb2191f8fc32192c864b259
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_41 roots_41 4 s ws hint
  | 1 => checkCutEntry dom_13 roots_13 4 s ws hint
  | 2 => checkCutEntry dom_43 roots_43 7 s ws hint
  | 3 => checkCutEntry dom_45 roots_45 7 s ws hint
  | 4 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 5 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 6 => checkCutEntry dom_14 roots_14 4 s ws hint
  | 7 => checkCutEntry dom_37 roots_37 5 s ws hint
  | 8 => checkCutEntry dom_38 roots_38 4 s ws hint
  | 9 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 10 => checkCutEntry dom_35 roots_35 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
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
private theorem z4_224 : ∀ i, 224 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_240 : ∀ i, 240 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_256 : ∀ i, 256 ≤ i → i < 263 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 256 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 263 → Z 4 i = true := (range_split (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 z4_112))) (range_split (range_split (range_split z4_128 z4_144) (range_split z4_160 z4_176)) (range_split (range_split z4_192 z4_208) (range_split z4_224 (range_split z4_240 z4_256)))))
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
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 895 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 880 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 895 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208)))) (range_split (range_split (range_split z5_224 (range_split z5_240 z5_256)) (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320))) (range_split (range_split z5_336 (range_split z5_352 z5_368)) (range_split (range_split z5_384 z5_400) (range_split z5_416 z5_432))))) (range_split (range_split (range_split (range_split z5_448 (range_split z5_464 z5_480)) (range_split (range_split z5_496 z5_512) (range_split z5_528 z5_544))) (range_split (range_split z5_560 (range_split z5_576 z5_592)) (range_split (range_split z5_608 z5_624) (range_split z5_640 z5_656)))) (range_split (range_split (range_split z5_672 (range_split z5_688 z5_704)) (range_split (range_split z5_720 z5_736) (range_split z5_752 z5_768))) (range_split (range_split z5_784 (range_split z5_800 z5_816)) (range_split (range_split z5_832 z5_848) (range_split z5_864 z5_880))))))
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
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1012 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 1008 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1012 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 z6_496))))) (range_split (range_split (range_split (range_split (range_split z6_512 z6_528) (range_split z6_544 z6_560)) (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624))) (range_split (range_split (range_split z6_640 z6_656) (range_split z6_672 z6_688)) (range_split (range_split z6_704 z6_720) (range_split z6_736 z6_752)))) (range_split (range_split (range_split (range_split z6_768 z6_784) (range_split z6_800 z6_816)) (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880))) (range_split (range_split (range_split z6_896 z6_912) (range_split z6_928 z6_944)) (range_split (range_split z6_960 z6_976) (range_split z6_992 z6_1008))))))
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
private theorem z7_288 : ∀ i, 288 ≤ i → i < 290 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 288 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 290 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 22 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 22 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 10 := S_47.noCircuit

def isoMv_59 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]
theorem low_59 : Lower dom_59 roots_59 goal_59 10 :=
  lower_iso isoMv_59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0, 0, 4)] (by decide +kernel) (by decide +kernel) low_59

def target (x : Fin 6 → Bool) : Bool := (17216960031640055553 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [1, 0]⟩, ⟨.not, [5]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [10, 0]⟩, ⟨.not, [11]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [12, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128379__k11_aux

theorem PEqualNP.Outside.V_meta_128379__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216960031640055553 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216960031640055553 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128379__k11_aux.upper, PEqualNP.Outside.V_meta_128379__k11_aux.lower⟩
