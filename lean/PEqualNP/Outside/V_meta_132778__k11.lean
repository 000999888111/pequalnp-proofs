import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_132778__k11_aux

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
def goal_7 : Nat := 0xcacacacacacacacacacacacacacacacacacacacacacacacacacacacacacacaca
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_38 : Nat := 0x5500000055
def goal_38 : Nat := 0xf0f0f0fc0c0c0c00f0f0f0fc0c0c0c00f0f0f0fc0c0c0c00f0f0f0fc0c0c0c0
def roots_38 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0xccaaccaaccaaccaaccaaccaaccaaccaaccaaccaaccaaccaaccaaccaaccaaccaa
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_25 : Nat := 0x3030303
def goal_25 : Nat := 0xffaa00aaffaa00aaffaa00aaffaa00aaffaa00aaffaa00aaffaa00aaffaa00aa
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_42 : Nat := 0x50500000505
def goal_42 : Nat := 0xccffccffcc00cc00ccffccffcc00cc00ccffccffcc00cc00ccffccffcc00cc00
def roots_42 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xffff00ffff000000ffff00ffff000000ffff00ffff000000ffff00ffff000000
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xcccacccacccacccacccacccacccacccacccacccacccacccacccacccacccaccca
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xa0acaca0a0acaca0a0acaca0a0acaca0a0acaca0a0acaca0a0acaca0a0acaca
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xffaaccaaffaaccaaffaaccaaffaaccaaffaaccaaffaaccaaffaaccaaffaaccaa
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xff0a000aff0a000aff0a000aff0a000aff0a000aff0a000aff0a000aff0a000a
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xff00ccc0ff00ccc0ff00ccc0ff00ccc0ff00ccc0ff00ccc0ff00ccc0ff00ccc0
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xf0f0f0fcacacaca0f0f0f0fcacacaca0f0f0f0fcacacaca0f0f0f0fcacacaca
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xccffccffccaaccaaccffccffccaaccaaccffccffccaaccaaccffccffccaaccaa
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xcc0fcc0fccc0ccc0cc0fcc0fccc0ccc0cc0fcc0fccc0ccc0cc0fcc0fccc0ccc0
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xf0f0f0f0000c0c00f0f0f0f0000c0c00f0f0f0f0000c0c00f0f0f0f0000c0c0
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xffff00ffffaa00aaffff00ffffaa00aaffff00ffffaa00aaffff00ffffaa00aa
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xffffccffff00cc00ffffccffff00cc00ffffccffff00cc00ffffccffff00cc00
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xff0f000fff000000ff0f000fff000000ff0f000fff000000ff0f000fff000000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xff0acccaff0acccaff0acccaff0acccaff0acccaff0acccaff0acccaff0accca
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xcc0fcc0fcccacccacc0fcc0fcccacccacc0fcc0fcccacccacc0fcc0fcccaccca
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xf0f0f0f0a0acaca0f0f0f0f0a0acaca0f0f0f0f0a0acaca0f0f0f0f0a0acaca
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xffffccffffaaccaaffffccffffaaccaaffffccffffaaccaaffffccffffaaccaa
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xff0f000fff0a000aff0f000fff0a000aff0f000fff0a000aff0f000fff0a000a
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xff0fcc0fff00ccc0ff0fcc0fff00ccc0ff0fcc0fff00ccc0ff0fcc0fff00ccc0
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xff0fcc0fff0acccaff0fcc0fff0acccaff0fcc0fff0acccaff0fcc0fff0accca
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_7
def pairsG : List (Nat × Nat) := [(0, 1), (5, 1), (2, 3), (2, 6), (4, 6), (5, 7)]
def r1sG : List Nat := [0, 5, 2, 2, 4, 5]
def r2sG : List Nat := [1, 1, 3, 6, 6, 7]
def mpG : Nat := 0x3f
def pool6G : List Nat := [5519116927233]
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
  | 0, 0 => 0x32322
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38f27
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

namespace S_38
def pairsG : List (Nat × Nat) := [(0, 32), (2, 6), (2, 34), (4, 6), (38, 6), (36, 32), (38, 34)]
def r1sG : List Nat := [0, 2, 2, 4, 38, 36, 38]
def r2sG : List Nat := [32, 6, 34, 6, 6, 32, 34]
def mpG : Nat := 0x7f
def pool6G : List Nat := [41945290252320]
def xsM : List Nat := roots_38.map (· &&& dom_38)
def goalM : Nat := goal_38 &&& dom_38
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa22c07f1
  | 3, 0 => 0xd913e385c98f37ffbea12614834a950169ecf1220aa7cb22
  | 4, 0 => 0x69ecf122
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xab0000000100880000008d00000005088000000881400000016a800000005000000040
  | 0, 1 => 0x5500000044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x814343731463145314331323
  | 4, 0, 0 => 0x1433
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 39 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f414f8ac1f870
  | 0, 1 => 0x76
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x346909abd9729a
  | 0, 1 => 0x7f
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_38 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_38 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_38 goalM u ys) : RunD dom_38 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_38 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_38 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_38 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_38 roots_38 goal_38 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_38 goal_38 := by
    have h0 : isConstB dom_38 goal_38 = false := by decide +kernel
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

end S_38

theorem low_38 : Lower dom_38 roots_38 goal_38 5 := S_38.noCircuit

def isoMv_11 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_11 : Lower dom_11 roots_11 goal_11 4 :=
  lower_iso isoMv_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

def isoMv_25 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_25 : Lower dom_25 roots_25 goal_25 4 :=
  lower_iso isoMv_25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

def isoMv_42 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_42 : Lower dom_42 roots_42 goal_42 4 :=
  lower_iso isoMv_42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

def isoMv_56 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_56 : Lower dom_56 roots_56 goal_56 4 :=
  lower_iso isoMv_56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

theorem low_15 : Lower dom_15 roots_15 goal_15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0, 1, 5)] (by decide +kernel) (by decide +kernel) low_11

namespace S_23
def pairsG : List (Nat × Nat) := [(0, 1), (5, 1), (2, 3), (2, 6), (4, 6), (5, 7), (22, 6), (23, 7), (16, 17), (21, 17), (18, 19), (23, 19)]
def r1sG : List Nat := [0, 5, 2, 2, 4, 5, 22, 23, 16, 21, 18, 23]
def r2sG : List Nat := [1, 1, 3, 6, 6, 7, 6, 7, 17, 17, 19, 19]
def mpG : Nat := 0xfff
def pool6G : List Nat := [25387937628417]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x16c327d6
  | 4, 0 => 0xdbf58b33a7c90e058a1670c087f6a35c21d5ddca
  | 5, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000fcc00cc550055ff0000c000c0ff0033f000f0aa00aa
  | 0, 1 => 0xfa00fa330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x4916441084460744165441304
  | 5, 0, 0 => 0x41604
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
  | 0, 0 => 0x50dccc55dfc08c0ff3af2aa2
  | 0, 1 => 0xaf2333
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf07cfc058f000f8f030f8fa7
  | 0, 1 => 0xfff303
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
  | 4 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb98739f5947df13970ab5b185f451fac435130c2
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_7 roots_7 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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

theorem low_27 : Lower dom_27 roots_27 goal_27 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c, 8, 10)] (by decide +kernel) (by decide +kernel) low_25

theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30303030, 1, 5)] (by decide +kernel) (by decide +kernel) low_25

namespace S_30
def pairsG : List (Nat × Nat) := [(2, 6), (2, 10), (4, 6), (22, 6), (8, 10), (8, 24), (12, 14), (12, 28), (16, 24), (18, 26), (20, 28), (22, 30)]
def r1sG : List Nat := [2, 2, 4, 22, 8, 8, 12, 12, 16, 18, 20, 22]
def r2sG : List Nat := [6, 10, 6, 6, 10, 24, 14, 28, 24, 26, 28, 30]
def mpG : Nat := 0xfff
def pool6G : List Nat := [24284114585094]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa000154015402828282844444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf080f0ccca0b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa0ff2ccda5f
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def pairsG : List (Nat × Nat) := [(0, 1), (0, 32), (5, 1), (2, 3), (2, 6), (2, 34), (4, 6), (5, 7), (38, 6), (39, 7), (36, 32), (37, 33), (38, 34), (39, 35)]
def r1sG : List Nat := [0, 0, 5, 2, 2, 2, 4, 5, 38, 39, 36, 37, 38, 39]
def r2sG : List Nat := [1, 32, 1, 3, 6, 34, 6, 7, 6, 7, 32, 33, 34, 35]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [43049111585025]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 2
  | 4 => 30
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd1d81a0a73351650
  | 4, 0 => 0xf9695d3cf9393048e7213d63e08831c1d0a42455cd4b4082cab0985ebd03a96db9693a0bb9298a1eb8211273b6fd1efdb2595ceb9f0277a17ea6ce1f7c0c25fb73b2a6f96fa607716ec2c0b36d592d156c28188f6829b51145b1378a45a9bd322f2ca424268db65e23a6000817d382da10109d500fcf36b7
  | 5, 0 => 0xe67e1034c4a547d2ba6e77ceb6f5a4a5a7119739a58940fea0788b9792bf07eb708f5669661cc8033e9727f53bfc7fd1059a1708
  | 6, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfa000000faff000000000000000033ff000000aaff00000033ff00000030f0000000f0aa000000aa
  | 0, 1 => 0xffea000000eac0000000c00f0000000fcc000000cc05000000053f0000003fff000000cc
  | 0, 2 => 0xcf000000cff0000000c00000000055c8000000c8ff000000c03000000030fc000000fc3300000033
  | 0, 3 => 0xff000000f0cc000000c0ff000000fa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x830988203
  | 4, 0, 0 => 0x5818f42196c49982043041240820f4345a042183043856f4305cd43340c431c2d44180c43056a4304094418e14304054
  | 4, 0, 1 => 0x19820435c0c43020c431d6c431c3040b40f42182d4307204c182b4306e04306c04305cb430575431c344
  | 5, 0, 0 => 0x4182043056d029a215814065818803041044182b0280c70ad0c15818ba3056053056082802b03d004305680305a04
  | 6, 0, 0 => 0x305604
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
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
  | 0, 0 => 0xff13f00031ff84ff1ffc4ff12a84
  | 0, 1 => 0x3ffb84cc0003bcce003b33fff38
  | 0, 2 => 0xcceff0001ef300fc00cc4fff0cc7
  | 0, 3 => 0x3fc4cc03fc4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaf77c220017eaff09fc220f42a8d
  | 0, 1 => 0xf76bdd0f43c2fcfe1422f0bfffa
  | 0, 2 => 0xfffc3d005423d8ffc8000cfe0c07
  | 0, 3 => 0x3ff2cfc3fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 27 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 27 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 27 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 27 then wireAt i else 0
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
  | 4 => 17
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdb6b3943d8a9a924ce294fa0cb872bd7bb4da4f5ae2f39aeab94918a9504079d7fe035d276e5fe7b630cbc932a0faba62810664a10cc14920e38f5ca0af3a4d203ada94b
  | 5, 0 => 0xa7717904a25e47989b5b93198fe2317a8ac538fc76e5fe7b5e2627a43bfcf2ea385d57c42b6625b42b3eec7d195b4b5b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2101000010a10140101061018110100000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2170020b18088
  | 5, 0 => 0x16db6d145
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_7 roots_7 4 s ws hint
  | 1 => checkCutEntry dom_38 roots_38 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 30 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 30 → Z 4 i = true := (range_split z4_0 z4_16)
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

theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a, 0, 1)] (by decide +kernel) (by decide +kernel) low_42

namespace S_46
def pairsG : List (Nat × Nat) := [(0, 32), (2, 6), (2, 10), (2, 34), (4, 6), (38, 6), (8, 10), (12, 14), (36, 32), (40, 32), (38, 34), (38, 46), (40, 42), (44, 46)]
def r1sG : List Nat := [0, 2, 2, 2, 4, 38, 8, 12, 36, 40, 38, 38, 40, 44]
def r2sG : List Nat := [32, 6, 10, 34, 6, 6, 10, 14, 32, 32, 34, 46, 42, 46]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [41945290252320]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 4 => 4
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcc5d20638f6b1d3b662cfb1208a8b586
  | 5, 0 => 0xdd72ead4d9456f18d2ed3719ba375f73add82a4b7bc1298c528307633743dafd12a8842b
  | 6, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88880000000155540000000282800002828111100001111aa000000aa0111100001111028280000282800000005555
  | 0, 1 => 0x1515000015152aaa80002828555500004444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x83574634143540432104
  | 5, 0, 0 => 0x63524506354463a525635275635205063214035204863525963525
  | 6, 0, 0 => 0x63524
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3083f20b6c33d1cb00c2e493c0df
  | 0, 1 => 0x2dbefec3f2e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf023f09a2c8301e313cfe5d340f6
  | 0, 1 => 0x3cfefeeffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 14
  | 5 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfe2ca5b1ec9d8a3dc59b7b69c35f6814c35b7acfba8b1925a77d6b6290721d767a6355754a21cfc93c99131a287ce286180f5eb1089b14a3
  | 5, 0 => 0xf007c948d97ab5eac59b7b69c44c091ac28cd7a4afb187209b4ce1c872c78a1561d03a915fba8dea3ed72c813677dc1a1b93d66004656b02
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6100a100000021000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x44cc621688
  | 5, 0 => 0x12482482092
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_38 roots_38 5 s ws hint
  | 1 => checkCutEntry dom_42 roots_42 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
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

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 7 := S_46.noCircuit

theorem low_54 : Lower dom_54 roots_54 goal_54 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55000000550000, 6, 22)] (by decide +kernel) (by decide +kernel) low_38

def isoMv_57 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_57 : Lower dom_57 roots_57 goal_57 5 :=
  lower_iso isoMv_57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

def isoMv_58 : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_58 : Lower dom_58 roots_58 goal_58 5 :=
  lower_iso isoMv_58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

def isoMv_60 : List (Nat × Nat) := [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 1), (5, 1), (9, 1), (2, 3), (2, 6), (2, 10), (4, 6), (5, 7), (22, 6), (23, 7), (8, 10), (8, 24), (9, 11), (9, 25), (12, 14), (12, 28), (13, 15), (13, 29), (16, 17), (16, 24), (21, 17), (18, 19), (18, 26), (23, 19), (20, 28), (21, 29), (22, 30), (23, 31)]
def r1sG : List Nat := [0, 5, 9, 2, 2, 2, 4, 5, 22, 23, 8, 8, 9, 9, 12, 12, 13, 13, 16, 16, 21, 18, 18, 23, 20, 21, 22, 23]
def r2sG : List Nat := [1, 1, 1, 3, 6, 10, 6, 7, 6, 7, 10, 24, 11, 25, 14, 28, 15, 29, 17, 24, 17, 19, 26, 19, 28, 29, 30, 31]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [25387937628417]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 1
  | 4 => 11
  | 5 => 196
  | 6 => 227
  | 7 => 30
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa2f6003c
  | 4, 0 => 0xfb4bc04ad53c3910b9e903479c0ed1239aad378792227dbc87abda1b74ae846e63ec75bd23d4e137080a0a08
  | 5, 0 => 0x488542c24770d52746cff4f641f7bea03f62f4013eec1acc3e6d88483cf96d553c3888bb3bfc1db13a78543c3a61ab6c3929fa81390011d0371413b336eca3b434b42d6e340cf8373248e3cb2f3e4ba32d0d66dd28febe8f28a52ac727b9bfe12746b1bb26b54792262fb06e256cd48e2399057821ad075b2153853a20d959ea1f8f70ce1e33f1491d85073f1d1f83ae1c419b101ae126f51a5a122c19e0f1341838123d17337ab21584dc5c15477c951518cd2d15004ce4144dd237135e1aa113015eb712a530df1209022211e7374210f548e4106015f80e961ac30e5581ad0c0024e6088abb1607277e3706c0904204dd425c040cdda202440df001388bc0
  | 5, 1 => 0x99f0a03598b3bfd5972db404970c960a96ebc90593811407925778218fb397d78eb853c98d2b3fa08c4fd808893ae5dd887f5fa9863f3672863a44c28525f5b88453385582cd307781d73a0381c6a7ac8153457b80a2d5e27beb8f327b93012479ec51b079c67cc976e6d14c75c5ecac758401ad75611ce67380d1c5733ee6c672b8082e7013bd7a7004d24d6c8eb7a46c88f8136c83d9af6900e9a4642d5e4f623f7186612db6236116ec806085dbc95c44eb5a5c416e755b0f668c59405b505441f52853f9558e515040d64faf070a4f6731104ed9fdfb4eb590ae4dcc68cc4d8a7dcd4c8ec1674be36d7e4b7afa894b4887044b2130bb4ac2208649cd86b0
  | 5, 2 => 0xfcf56042fcb0da96fbdca7c6fb63005afb361773fa985575f82f9f22f7b168cdf61c9416f3d3ede2f333b5c6f1536aa5efce7520edcf6034ed06c904ecc10016eaabacffea985d8eea338dc8e85342a7e6ab355fe46cd8a6e0bf2c63ded32e46dd150223dc6f3ec9dc1359c2da078d19d9c5a21ad98d0246d7f23a02d781ab30d6f0149bc99b1766c959e6c5c8cbc670c7b9be43c7b0f145c3c09782c305114ec29ed9aec17358b0c01e401fbf57650bbf421ed0bd6b66eebcf186c1babcda6eba1b872db83af5fbb591e143b5213178b1016b68af7c1b19af62d128aef7d6beaeb9e5b3a9e72701a911e168a6d1576fa5faf07aa4e8d0fb9d796ac79b050dd0
  | 5, 3 => 0xffebbde2ffc03c01fe3bd5e7fda6a2fb
  | 6, 0 => 0x4ad7f59e49cd86b047dfadaf47bdfd5c472e25f7466d415d44ab08dc44686d62439320594188c1e53f40cb2439a9873234b1055a3414ebf133337731317b6a5d30b117c62ecf4ee82d2c60c42c4f21532c3561912beab2922b9949ce2b0e128c2b00d0ed27b9bfe125bdec562543e2f4251e67732515df97242c38c62200a8ef21c6893b1eb997e31e69702e1e50a10f1e2551cb1b578f6c1b2ce852197bee94162a946a1569483014e17f6b1463a74f13f52d3d13047959117fcf9b10f548e40eeeef0e0d764c590d59fc0a0c2c5d320b6d4462089098710752e6ef042f0bce0414e23c03732ac50325436802280c6e01e6216f01d992f200dfd25500514cb8
  | 6, 1 => 0x8bfb604e89d3d45189b3f04d88fe8748887f5fa98845d8c9863508a88508766b849006c082dce69480f7dc487ffaa54e7f95d5887f482aa17db58a677d809bfb7cab4ef27a66340b7a04c1c178a547bc77f7b44a76fa7d5075294717748073fd73ab26f47308fdf9712a8d656f92c96d6f28fa686efe5e576ca48cbc6b4ba5226aba946b69f37477687ad1c266bb133662c36fa2619370f86011f9b35f9423af5e711a685e2e0e305b646e91599be9b258ee850b58c267945801216e573d806456ecb03455e50f0855a50e76552de63254b1cb1253b9c92352b9fb6451a58dc9515a7b844f6731104e94281c4e3d58664c7a1e3a4c6898454c17dab44bb984cd
  | 6, 2 => 0xdaff2ab7da3081add96ae784d8f0e129d8d3f1efd8344ba8d783507dd6950074d57eb0fdd3cfd008d30707b7d0e62d29cd39c9f0c7a91225c439a1f2c26fae9dc24fd42dc1b149bbc13b0927c079b776bf55ea1abaa62ab4ba91efa4b9ac9224b98e8086b53566ecb41bdfa3b127d7c9b066581eaf59c7e4af19960bae08a91fac6d0390ac267a25a9e72701a7ae2369a6d50d89a5ec9609a4a97db2a25fa3a0a1e6fc1ea1626ca6a096d74e9ff48b659fd341cf9f0750a19ee863539eb86ca49e97a5c29e3021749e13164a9d5a4f72992a284c94d5951792b4184b92967d77916e0131906efd64902a004e8f9570a78f5b40ab8f42715a8d14c11b8c4ddda4
  | 6, 3 => 0xffae031bfed8b612fe96cb13fd9f3052fd6bc8b9fd51d08bfc66f20ffc36fb60fb6ff64ffaa0890df80f4001f7af5776f6f5b8b8f53d8cc4f414322bf1e8a254efda1a80eea19148ed2257f0ecfb3426ecc10016ec4ef7f4ebdd5816eba9b53be73aa1c6e5514195e5397cb5e43c45bbe39fa026e1e36360e1c23c68e0ecef5fe05b7550df948c29ddb26098
  | 7, 0 => 0xf6f5b8b8ea902df2e39fa026e269044ac3e14ac6b98e8086b762f0afb41bdfa3aacb8ff0a78f0814974979bd92b4184b8fd54a8789b3f04d7f5dffb967614a7962f72036599be9b2564c93562c356191258c480e21a8620b202fbf561f16380d1e29e5df14e17f6b0d59fc0a0c5cc51009e2bbbd090d6eb4
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x99999999000a000aff00ff00f0f0f0f0aaaa5555ffff000fff0aff0acccccccc
  | 0, 1 => 0xaaaaaaaaff05ff05fff5fff5f5f5f5f5fff0fff0000f000fccc0ccc0ffff0000
  | 0, 2 => 0xfff0000033333333f1f1f1f1ffffccccf0f0000055555555a5a5a5a5cccc3333
  | 0, 3 => 0xfffafffaccc8ccc8ffffff000f0f0f0ffafafafa0000ffff000033330f0a0f0a
  | 0, 4 => 0x5050505cccfcccfeeeeeeee88888888eeeaeeea00550055e0e0e0e000ff00ff
  | 0, 5 => 0x5555ff0fff0ffcfcfcfcc0c0c0c0ffff3333ffa0ffa0ff55ff55ffaaffaa
  | 0, 6 => 0xfff0eaeaeaeaffffccc0aaa0aaa033303330ffcc000015151515aaaa0000
  | 0, 7 => 0xfff0ccc00000cccc05055555a0a0a0a0ffffaaaa0e0e0e0effeaffeacccc0000
  | 0, 8 => 0xfcfccccc11111111ccccccc00a0a0a0af0a0f0a0eee0eee0ffff00330000ffcc
  | 0, 9 => 0x333f333fffeeffeecc88cc88fffff0f0ffffeeeeaaaa8888fffa0000ffe0ffe0
  | 0, 10 => 0x33003311113333f0f5f0f5f5f5f0f0ddddcccc00050005fffcfffcf0e0f0e0
  | 0, 11 => 0x44444444fffffafa0000aaaaffccffcc50505050fffffff0ffffffccffffffaa
  | 0, 12 => 0x33330000eeeeccccfffffcfc55550000fefefefeffc0ffc0fafaaaaa22222222
  | 0, 13 => 0xff88ff88eeeeaaaaffff8888
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80803
  | 4, 0, 0 => 0x101401140a1080f4102c70041034289410146094102c0804100400a41014486410142074041400640a100034
  | 5, 0, 0 => 0x102c2800ca20f85085944050071128842007a05101420f32a7cb850801441f0a10f29d281479c51614d8034a202801419410b0a007a880a109195101420030a5c2841e5944052a007a940a109925
  | 5, 0, 1 => 0x102c2a61ea216ac1e8142842458d2ab10107a0510146004ea200123881442a0a6c02820a1000f510a428038a20604008144280a58e28808013a05101530f14a2c28f2c6942844a90d28816151895
  | 5, 0, 2 => 0x101448f68a7c2840069440508987a8816147b352820d8440ac82840049440508018a85083cb1a5282029238a1420060bd442e003c5285084c7995282028c08a50405089d4f8b0a00d2885c140125
  | 5, 0, 3 => 0x10156ac24aac405084944390a1002880a107b35101401c30aac40b0a3d4e940a6c22940a11c125101508024a2c2801edd44046c0102881a2c28056a205851ea205851801440b0a013aa80a00e1a5
  | 5, 0, 4 => 0x10a420044a202122c8144290a10b2880a01e275101401238a5040b0a6d4284003dba8816144925101448f14aec28460595a880a107a880a3ce195101400f74a202842c8944044a9102880a100275
  | 5, 0, 5 => 0x521420034a205bf0a3d54050858d28816152a450a1002234a2029b0029441f0a01a294107c58550a3cb1c34a142381e6544050849f2880a104925102c2b600a2028400f5441b00f1028850142195
  | 5, 0, 6 => 0x101401c4ea21f85083d441f0a0052940a1091a5561420f32b04284003d440b0a787a880a6c21950a1000f80a504280a714a083e14228816149165101479614a10012406945970a0092970a0078a5
  | 5, 0, 7 => 0x562140508a20796388145850048d2880a1124650a0078a34a205858a3d429b0858d2883600e20510a02a100a202008881441f0b0c02880214200510142122ca2028c00714b85080092880b0800f5
  | 5, 0, 8 => 0x3ce2034a5040424814a08521422cc0a4c0125103828400b2c40509294a080a111288161404453f2458500a14200246944480a007ab20a1079650a1079a32a20f8500f144058e10928850156ac5
  | 5, 0, 9 => 0x10a02843ca74a05084945970a247a883610b205102c2a300a2001c888144010a00e2880a48b1c5102c29b12a7e485080144510a247a880a30216510a02d000a202842c9d440b0a3e7a889c1424d5
  | 5, 0, 10 => 0x107c28412a2058536594d840080d28b2e14d805561420f34a140123869428c0800d285080139a5102c280a4a2020f40654b8508247a94102c2925282028f14a20f850071441f16144acc10146005
  | 5, 0, 11 => 0x282079c40a082801e29441f1614f2880a107d651016a8400a202d400494405094c92880a0090a50a1091a7ca2028c00b1420f2c80d28b2e1479651014200a4a742841e654585123cd29410142125
  | 5, 0, 12 => 0x107c5852ca142091e69440b0a3cca9f165c2805
  | 6, 0, 0 => 0x102c2801ef1840b0a007a461014225003d84280a1002c60050284263d6c94101420f610142001ebdac080a1000f6282029b083d8405083d81661014225004980081614012500202801e295d885014200610142001f5d8005083cd3e5
  | 6, 0, 1 => 0x101000f38818005361001a53a202841e598284003cd5d628202801e71845c0a10012698202841e59840b0a6c00f61014200256d8e880a6c2006002028400494284003cb1a610142007049ad08161400f61014236003d80080a107995
  | 6, 0, 2 => 0xb220284003d841f161400f676202841e5982ad080079a61014d84003d8a08501420069650405083d80085c1400f5101420f24598005083cb1a5b420284003daf080a6c200610142001f198008003ce205762029b0801840536100126
  | 6, 0, 3 => 0x101000f2c8180080a10027510152801e718405083cb6060050284703d40080a8400f5102c280123d84280a0079c6102c2801e71841f0a1000f600504280a116e320a1000f610152a1003d8405080095f600c8284003d4014101479c5
  | 6, 0, 4 => 0x1014d84009d844e0a1000f610a02844a01800836100205102c284123da5880a1000f600202ad583d402b101420f510a0284860180080a0091c576142001e698a080a6c2006b02140508018284003c91a61014200247180080a302005
  | 6, 0, 5 => 0x20284123d44280a1003c610a028400918405360079c610b42001e8180141014d84511702801e7184620a1000f61144585003d8008083cb20510a0284013580080a0079c500202e108014405080091a60020585123d4a080a107966
  | 6, 0, 6 => 0x102c2841e5985970a1000f610142001e898a05080079a61014d844a0180081614d8051014200245984280a6c2006102c29b0801a60808007a061144284003d8405c61000f628202ad083d80080a11b005102c2801e5980080a107be5
  | 6, 0, 7 => 0x502841e69441f50142006002029b0801441f16142006002028424597294101420f6101420025919d8808007a06102c2ad003d8404003c920610142251e59800816147965001000f406940080a112a45002cb85003d44280a107966
  | 6, 0, 8 => 0x10a02840071844e5014200616142001e69a6080a10012611702841e59a608161400f600202841e594405099800f628ec405083d80170a1000f5117029b080180080a6c03c5101002c1e818a080a1079261015684004980083e2c2805
  | 6, 0, 9 => 0x10a8284003d841f0a6c20060014200246940080b1c20f57620585003d80080a1330f5102c2801e4982844a0079a600214050071400b0a0079a53a2028400498405083cb6761014d841e5980083e14200550142001e698405003ce446
  | 6, 0, 10 => 0x10a0284008980080a1004450a6c2001e698e940a1000f60130293003d6f080a1000f6b8142001e698405080161267620284003d8284003d21a600142001e69440b0a0160f6ca20284003d9d880a10012628202001e81b4080a1000f6
  | 6, 0, 11 => 0x2140508594405c66c200628202840049803b0a10030510112801e818405084c0126002028400894405083cb1a628202841e65801d281420f5102c2801ed18a08161400f6002028f2c7144280a100166002029b0071401410107a05
  | 6, 0, 12 => 0xa1000f34f980141014212510142001e9d840b0a0078a6101000f4881840509a400f63a202801e718a080a1128f6005040b0a3d4a080a1000f628202841f298a08501420f62820585083d80080800920510a02ad0801800852142005
  | 6, 0, 13 => 0x10142001e658a08b81420f6002029b085940280a1001a5002028039114405c21000f6102c2a5003d8a080a107a46106c2001e818014101420f511a8284003d9d880a0079c6101400f2471a60850142006001400f38694404003de206
  | 6, 0, 14 => 0x4280a100126102c28400498405080078a6
  | 7, 0, 0 => 0x10142001e5980085014200510142001e6980080a0079c510142001e718405361000f61170284003d840508007bc610142001e9180080a1000f51014200703d80080a1001251014225003d8008161400f510a0284003d840b0a1000f6
  | 7, 0, 1 => 0x50405083d400808007a052820284003d8405084c00f61014200583d9d880a1000f610142001e498005080079a53a20284003da6080a1000f61015684003d80080a10796510142001ec180080a6c2005
  | 8, 0, 0 => 0x80a1000f5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x98cce410000000003fc04f93c3c2a90ce79ffc0339003fc04ce00338
  | 0, 1 => 0xa93328606ffc3dffffffffffcffbf93ffc606c0039c800300ffc0300
  | 0, 2 => 0xf90030031ffcc7f9fcfc3ffc0338f90030056ccd79aff0ebbce3ffc7
  | 0, 3 => 0xf93ffc6c800300fffff0406c3c3df93f3c6003fcff003fcc70003c04
  | 0, 4 => 0x6c0c39cec0339ef333be8800200e93338656c0179e930382ffc03fb
  | 0, 5 => 0xcc7906ffc3dff3c3fac800300fffffc7a93fe8656ffd7da93fe86
  | 0, 6 => 0x3fcc6e933386ffc0300a933286313fcc6ce0030016ccc79a900200
  | 0, 7 => 0xf900300000003806ccc79a930282fff3386060303ce93ff86ce00300
  | 0, 8 => 0xff0033810ccc41ce003000003004a93c282e933386ffc03c3003fc3c
  | 0, 9 => 0x37ffcffef3ffbe8800200fffc3c2fff33bea900200f900300e93ff86
  | 0, 10 => 0x31c00c310ffcc7fffc3fbfffc3c2dec033806c0039ff3fffee93c382
  | 0, 11 => 0x4600138ffff3c60033086ce3ff3c500c140fffffc6fffff3cfffff86
  | 0, 12 => 0x31c0000ef00338fffc3fa56c0100ff3f3fec83ff04f9333862133086
  | 0, 13 => 0x883fe04ef33386ffc0300
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9a99a880b4000ff4bfc20f03c3d0ab66570ffea80fffffc2fce157f8
  | 0, 1 => 0xab7328ff4bfc20f4bfff0f4bcff0f4bfff00b4000fc4157f0ffea800
  | 0, 2 => 0xf4aa80031ea807f0bcbd0ffffff8f028000548cd70a4b0ea0ce00007
  | 0, 3 => 0xfffffffce157f8ffffc200fc3c2ffb7f3df00157ff00000070fc3c2f
  | 0, 4 => 0x480c20cf557ffef777ff8a11288ef777ff0000150e0343d00b403df
  | 0, 5 => 0x4570ffffc2ffe3d7f8c0143d0ffea807f4bfea0f4bfd70ffffeaf
  | 0, 6 => 0x157f0eb773dfffffff0a03328030aa800feaa8001488c20ab62000
  | 0, 7 => 0xf4bfff000157f80484d70a030280fffba8f0f4342ffffffffce00000
  | 0, 8 => 0xfe3d7f81088800ce157f00b4300ff03c280e4377f0ffea80700157f8
  | 0, 9 => 0x3bea80ffffffffce156a8fffebd0fffffffab73288ffea800f4bfff0
  | 0, 10 => 0x1400071088807f03c3d0f4bcbd0de9dff80000000febfff8f03c3d0
  | 0, 11 => 0x4404570ffffbdf001128ffebfff8500c150ffffff0ffffff8ffffeaf
  | 0, 12 => 0x31ea800ef777f8ffffff85488800ff7f7fff4bfff0fb7b28f2162007
  | 0, 13 => 0xfebfea8ef7328ffffba88
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 107 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 107 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 107 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 107 then wireAt i else 0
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
  | 4 => 2
  | 5 => 360
  | 6 => 304
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x62734fd610a4fc75
  | 5, 0 => 0x317b6a5d3156eaa430ce05b630a6540f302ceae62fadeba62ec8cd1f2da2906d2c8758272b48ecf92b0e128c2a63970b2a5546e0290f041826178d9e25bad1b4255006622515df97249b183d24687af0237b1753222a414b207a04341f16380d1eb997e31e4cc2081e14c3041c3723c71c1ae27418afffba17273acf151b23f914e17f6b137692ce1302018512a81bdc124bdba9108a4e490f8326dd0f138ea00e68765f0e3ba1d90dc07dda0d42a7d60c5cc5100c3ac9150b6d44620b12f7dc0abac10909ec53e709d43ae40913e71608d8769f08beeedb087b1dd70871e9ba07a0fc86076aa47d040405ed033350e502ed933702280c6e005db61600514cb8
  | 5, 1 => 0x5801216e57c7d3895775563356b6f15155950b12554f6acd552de632550d7fce5493a54353b856ce53ad895052d9bb1d526e3f6d525d1aeb51a58dc95051f0285050ba4b501800044d79701e4d1b1e694d0c84074bb984cd4b749b334a3133db495cf2ed492f804c48caca07489c5f24482bbd3947edd576472fe0d0472e25f746dddf02466d415d463c9e1c4635120e45fb256445f2f607454591604274733541f0a5384182401c3fe444983fae69ea3f40cb243e23653f3dd884753d0eb9dd3cb3caff3c6618d03b8d2e423af23d9f3ad6fe5d38f07d3a37d782303763a41a36c59b0736348a50354f29f93548877d3474b2fa33832b1f33752c4332f3ca58
  | 5, 2 => 0x7ffaa54e7fd3d7517f95d5887f482aa17db58a677b7e899d7afa3a72797721737941ed5179238a6e787139a076fc77b476fa7d5076f70c6476a966e3760afca27534290974dfdeb17368a1d6735924f87331cf507328194e7231c77071668bee709c14c5707c6982706ec0c76fd4db9e6efe5e576db928d66d60f2036cdc628b6b4ba5226aef04f86aba946b6a81468669cbb2d06993849169402742691c4e00684e7e0f684073cb6804c3ed6774f152676e98c967614a796753b54f668b7e9164a223b16415375962968379619370f860af2ed95fc73f255eb053415e2e0e305c2804ad5be8f34959b5a0c4599be9b2598bb7f7593f498858ee850b58923225
  | 5, 3 => 0xb1cbde37b10af99db0d061d4b0b0bd70b01ba4e8b00ac050afb63ba0ae8e567cac6d5da6ac1ff85cab287fcda9840ffca92c567da8ef0095a7ae2369a69f33f1a679209ca63a8704a5ec9609a5d69f94a5d156c7a5404610a4f6d530a46ad70ea2fd4662a2a221aea1e6fc1ea1626ca6a04c33da9ff28ba39f49c5ed9f0750a19eabf2ca9dd12f719d0fb1089c19229d9bb7dd679a6608099990ca669785e30f965567a795abcacc94f4b06c937436b09333230c92b4184b91d6881f913ca2f68f9570a78f7fb5ba8f7938638edd437e8ea5022f8c4ddda48c2b3f6e8bfb604e8acfdfff89cd528889b3f04d8815307983d393fc8225600d81b3d79c80f9cca8
  | 5, 4 => 0xe05b7550e05a9e82df753c03ddb26098db72e8f3db59c1c8daff2ab7d8f0e129d8ba0fd0d7e93771d6e73a47d6ba86dbd5e95d62d5584cabd4b06134d48a820bd448970cd44672bad4167c0bd3cfd008d3229a7cd32203add21fc99bd1c86090d0dce8c6cfaaf9becdf71ee9cda9243acda20253cd601754cd39c9f0cc8c6549cbcb429dcb7833afcaf8ed9bcaf4af09ca21dbafc9061393c845b7bac7e0e7f4c68111f3c6503417c6376e2cc6009cd3c4c9dd80c439a1f2c41e0c58c36bcc95c26fae9dc1b149bbc1165d0bc013ba22bc434609bc18e02dbba87392ba0b219bb9d4f5e9b9cddc46b69ebb58b4fba976b41bdfa3b396b78eb305a6d7b1eff5f8
  | 5, 5 => 0xfead6d16fd51d08bfc736627fc66f20ffc36fb60fb0cb5a4fa1d6dfaf942ba6ff92e3718f8b3d165f763577ef75c1fc3f6fc2e39f6f5b8b8f699188ef6880871f489cb05f2f76148f29c27e7f1dfb71aeff935d5eea19148ee37a875edf42ca1ed97d9bbec1085feeaa7fc35ea902df2ea843b23ea2a39dee9ad7f12e7bfa2fae7580b59e63d2c77e43c45bbe41fef24e3c142aee29c3e95e233d50ee07247ae
  | 6, 0 => 0x3216e1eb315e8b562fe39c9c2eb518e42e7f03062e7c0c3b2e71161b2e2c14012cde55712c90cafa2c56ab272ab416b62a7c12ed29bbdef927bebc302610100d258c480e24daf21d21f7589221c99be521a8620b205f4d0c202fbf561fe940211f16380d1e3bac671e2ba0b81e29e5df1e22b53a1ceeb5ef1c4151481c27b8bd1949af151773a969173a358216aba88315fb06b4151f25271495c97613c971101361d8b813195c2512d2d5111288ee2a122cc054116b79041070a54c105d54730c904c3a0c5cc5100be3030b0b7072e20ae759fb0a03e2b509e2bbbd0974d4bb090f6918090d6eb4086b51060728aace055409fa01e731fd019d2ee6001d64ce
  | 6, 1 => 0x6add4a646ad94e7567b4cb3267614a796674f84b65d90366656abff2648bc13a6432baff63f4caac62f7203662446dd561b03f6d6029e0ea5f84236f5c34cd135c2e13b05b4f406c5ab570fb58e6f25c58af97845865448157f58c90579c512c57647bd9569c8b9056832b8c564c93565606e48855eec41154a7d77c522a38b65171b7b95158812050ce08e5503dad394f6aa5084d06bc8a4c67d2ee4bb75dea4975830c47e1d63d4769226c46261df443e31893431deb01428d035440755b0e3fd137863f63e2d23f4a3df73e4f75373e49a4933c94afaa3b1e5a1b3ad6a0e1398cdb56377f2b0434b0cb8f34868e87340a509433d80d6532db405e32d3405c
  | 6, 2 => 0xa0d53b089f9ebb499f4e83cf9ee79dfc9dcd98c69d7cd1db9d4bf3ff9bc0cb71992ad461989ce8d798121cf397d8addb974979bd9546424994580ad793cd9f949398e02491c7c61d91223d3590b3b74b9069c14a8fd54a878ce78f538c461a4b8bf7695e8b1425c98acd7796894af97988c79e1f87cc21bc86981ddb85a091e5840e858a839f2b3c82ab109b81788a9180abcf998033d1dc7f6e88bf7f5dffb97f2d989a7f162ddf7d2e058d7d1bd78a7cfbddfb7b72526d78b4bbb3778f0ba9776eabe0770f4e3f764585d575ff193a75ad1971736c0bfb6f89a1c16f367d346ec079dc6e312aad6dd75a7a6d5a53076bf2120f6be43cfb6b17bd386b00efa6
  | 6, 3 => 0xd8205cf3d7d6baf5d5d7a2ced55cb1a2d48ddcfbd4876499d4201d1ed36f260fd33acc35d1cf2b62cfaf914dceef2316ce900a5ece52c4facd94d876cba2ea2ccb3a316acaea9644ca5afc2cca3a6bcec9ea7394c9c2cb20c9b67325c5375be9c522e6d0c4ba6a74c459b9f3c3e14ac6c31e2fd1c13a43d0c0ea4b96bfe4b3a3beb7bba7bce62531bc35b019bc0693beba4884f5b9e3b15eb799c159b762f0afb74dab72b6ae09a1b331484eb32f8d75b2b1ba1eb1ed5575af2c8d4bade2fa2fadb72379ad70886eab4232a2aacb8ff0aac2f11eaabbcf99aa9dcc29a99b710ca8c42078a84eabcda78f0814a6cea3c1a2ce3168a252f922a18c6593a1454acb
  | 6, 4 => 0xffbd0d8efe66fc6bfcd0e089fc4bc64afa9d9133fa7302c7f987e2b6f9818a2df93d6d4cf8e7a504f8172bd0f72948c0f65e095df62828bdf609668af51082ecf414f67ff316a25cf2c3a399f135d61bf1063df3ef362d54ee9983a6ee3af611ee22fab7ec16e3e1eba23326eb523aecea902df2ea5995a1ea4f2e78e9fbb7f9e9d777ffe9a3dbc4e6a1530fe67ee6c5e618ab32e5c07ab4e4063d6fe269044ae214b9b9e20eb7c4debf3aadde666465de17f42adc6c9a6ddb6fe451d8534a6b
  | 7, 0 => 0xd5d7a2ceceef23169dcd98c6569c8b9034b0cb8f
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc910450038804000e1010020440400c41010000000800c81010021040400061010031440800c510100000018000a1010000000400000070000001400021010000000c0000004d10188040000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x20
  | 5, 0 => 0x494e67956871d0d3b16251d27410e2300a029062
  | 5, 1 => 0x29c4f13cd25250d31c691a0a66c6072946252446
  | 5, 2 => 0x2bc4602d716094652a22114c22c40a3340631920
  | 5, 3 => 0x6c4c5312281992a3b069538a9125888b8a663c43
  | 5, 4 => 0x195b17c8e9148e589c7003c053262c4b8ef095e6
  | 5, 5 => 0x61e49740e531cef8bd2b7bc48998660298019512
  | 5, 6 => 0x14e5498a97bccf30e4549cc31c402319e74bc03
  | 5, 7 => 0x3c4250d4c515af219e060d25000e620d1268951
  | 5, 8 => 0x3348589192280ce23c8f52545050403814b919b3
  | 5, 9 => 0x21a242818970cc300144418aa4312270def22000
  | 5, 10 => 0x7984f888a891482314c233c4739a4580d4988de5
  | 5, 11 => 0x800d279620
  | 6, 0 => 0x1a4e949ce328ce62b06851c06024e879e22380e2
  | 6, 1 => 0x49d237a8c51184623df0388e94bd203b0433bde3
  | 6, 2 => 0x79ce67bc8960d4f3bd9130c43194e288ce700cf2
  | 6, 3 => 0x91c4730d244c84f29ce7798050186f19caf034e7
  | 6, 4 => 0x188c07a4a33a4e63a4a911ce9514e8388e91a04f
  | 6, 5 => 0x79e27395e539ce20000320d091246f79c09008e9
  | 6, 6 => 0x19cef100e92944238c46514c74a4f2130aa48c43
  | 6, 7 => 0x31ce739d26380c701ca403cac03e42390e33c5e7
  | 6, 8 => 0x49cf13bc4911a453a5c03192f3a52f288ef3a4e8
  | 6, 9 => 0x2bce3194a703c072bc43
  | 7, 0 => 0x739ce7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_25 roots_25 4 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 2 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 3 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 4 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 5 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 6 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 7 => checkCutEntry dom_7 roots_7 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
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
private theorem z5_192 : ∀ i, 192 ≤ i → i < 196 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 196 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192))))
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
private theorem z6_224 : ∀ i, 224 ≤ i → i < 227 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 224 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 227 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 30 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 30 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 9 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 9 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 1), (0, 32), (5, 1), (9, 1), (2, 3), (2, 6), (2, 10), (2, 34), (4, 6), (5, 7), (38, 6), (39, 7), (8, 10), (9, 11), (12, 14), (13, 15), (36, 32), (40, 32), (37, 33), (41, 33), (38, 34), (39, 35), (38, 46), (39, 47), (40, 42), (41, 43), (44, 46), (45, 47)]
def r1sG : List Nat := [0, 0, 5, 9, 2, 2, 2, 2, 4, 5, 38, 39, 8, 9, 12, 13, 36, 40, 37, 41, 38, 39, 38, 39, 40, 41, 44, 45]
def r2sG : List Nat := [1, 32, 1, 1, 3, 6, 10, 34, 6, 7, 6, 7, 10, 11, 14, 15, 32, 32, 33, 33, 34, 35, 46, 47, 42, 43, 46, 47]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [43049111585025]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 2
  | 5 => 33
  | 6 => 62
  | 7 => 14
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf959f1a7b4404de7
  | 5, 0 => 0xf7c1af1af35b2addebbd1d66e24e2be1d370b8b6b2d3fba4ad675019abf649b5ab9a6d34a83169d9a39f70b4a0e6a18598d9d943958e356c8c8eefb6876feb4b7f2e29e379aaad77747a5e346813567f61df72e559045b7254070b6752027ba34ab377e848dd25c24140cd9740ad272b33a567042c5cb18229d8db7929ad6990255ea7f2
  | 6, 0 => 0xf7665bf7f365579cebd58249e951ac40e1ccd6d3e10fead8dd60eb97da8bdfaed2ad1fe8d0e03d03cfd813ffce0b311ac6174aa0bfbf85dbb7e37ecfa473f9b2a19eedc9a145a79a94ef92c192e9897d88c56a817cf4cfdc7b86ccb67436c2fc6e5a50326cee0d7a6ce020e06b6f1a7c6b6a5fa76b5a1d126b4aab856b133dfb6a463b7569753411605f724c5ec168625cf4857d5852aa0a550706334c7768a745e89c5641ee0ce13eeadb903ea6faaa33f32efb33ec86d532acd7443088422c2ece6e812d532f8b2ca0dbd51bd883b619fcdcbd19e066be187d2c39140214ae137fdc2e12550207117b4c6a0f49110e0d7c2e290bde243f
  | 7, 0 => 0xec19ac9cd975ad84d37ae575cec1e1d5ccf4fef0cb56f506a088bb9f7f3856a27bde9db23f42ac8c3c6da0a32c66de410bf0396e05616d1d
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f5f5cccc0000ccccf0f00000f0f0cccc00003333ffff00000000ff000000ff00c3c30000c3c3aaaa0000aaaa
  | 0, 1 => 0xf3f30000f3f330300000303000000000ccccffff0000aaaaf0f000000000050500000505bbbb0000aaaa333300003333
  | 0, 2 => 0xeaea0000eaeaffff0000f0f0ffff0000fafa000000005555cccc00000000000000003333ffff0000eeeecccc00008888
  | 0, 3 => 0xffff0000303000000000ffffffff000033333333000000000f0f00000f0fc0c00000c0c0030300000303baba0000baba
  | 0, 4 => 0xffff0000fcfcfcfc0000fcfc111100005555ff300000ff30eeee0000aaaa000000000505fafa0000fafafafa0000aaaa
  | 0, 5 => 0xfcfc0000ccccfefe0000fefe0c0c00000c0cffff0000cccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x8510040c20404
  | 5, 0, 0 => 0x742140714c0c221b50c2680654308560850c2157215608b008554308521421464d450854c049510c215050c23c0394c08518d530214b214308520a50c214921430871465
  | 5, 0, 1 => 0x31d08521430866d450e4140214c0854c8531d08519420086de50c2163214284521e50c2146894214b19450c28486d4308521450c2805215f085008508518a794c08521e5
  | 5, 0, 2 => 0x30851a55
  | 6, 0, 0 => 0xc214602963030a61466a021464c069c308518060c215a00860c214020e600214021e50c214601260030855c650c2153008601608b180508518078d60150c2146500308021b50030a114850c29850086
  | 6, 0, 1 => 0xc214021c600284519e544c0c214660a614601e60030a119b50c298601b60c29a1146600308519450030a014650c214021b6583085008654c0c214660c2986680600c08519e500c0c219b57430850086
  | 6, 0, 2 => 0xc214601963030851886a0c0c214660c23c518060c2aa1146600c08519353030851946a0308500860030a668050c214600d65430a114660c214b00860021806de50030858c650280854c053030851906
  | 6, 0, 3 => 0xc2ac51806743085180600c0852c6500308518a50c23c5008600c0c2148508518021e6a0214601e60c218021b60c28451886a0308601b6a030a114660c21806e960c214021e6
  | 7, 0, 0 => 0xc2146680600214601e50c21464c0600308601b50030a114650c2985180600c0c214650c214601e600308500850c21460086a0308518060c214b18060c214601b65830851806
  | 8, 0, 0 => 0x30851805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcf5dff70f00cf0cf5cf040f0ff0ffff0c00f0af0083fa3c0baacaa0c
  | 0, 1 => 0xfffff0fc05c30400000f0fffae0ccf50c0010210f3fafaa0cf0ff30f
  | 0, 2 => 0xafcae0cfffcf04fffef0c00051f30f00c00000f30ffffaefc0f00c00
  | 0, 3 => 0xfffcf04000f3fffffff0ff0f000030a30fb0f00c0030a300beadeb0c
  | 0, 4 => 0xfffcff4cf5cff450351f3f0ff30cafcae0c00010f3efdef0cefdae0c
  | 0, 5 => 0xcf50cf0efdeffc00000f0fff0cf0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcc0df60ff0fff0cc0cf20ff0008dfff0082fc0f040ccfcf2faacaa1d
  | 0, 1 => 0xccfcf2f0000000000ff70fffaa9fcc0000011310c2aafaa1f00f000f
  | 0, 2 => 0xeecef3dfffcfa2fffefbf0005560ff00080000000dfffffffff0aa90
  | 0, 3 => 0xfff0082000ff7dfff008f00f000233f30dfcc0cf2000f000faacaa1d
  | 0, 4 => 0xffffff2ff0fff00035562fc0f040ffcaa9d0001040eecef3deecaa1d
  | 0, 5 => 0xff0fff0ffcfffd33030d0ffffff2
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 44 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 44 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 44 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 44 then wireAt i else 0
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
  | 5 => 156
  | 6 => 253
  | 7 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x65a59d6764fad3ed63959ee26105263d607ff0c05f3843585e21a0ff5d344ce95cc813145ca1f07b5c99cf615a017e9158ac8a7657063b5155a010ac51e603b251a0f26b4b655f3246357c9045bf42a23ef0e70d3c2075b13c16750c3b576e7939955dc237f55c2d371896cc36dcd79e35a2d593358f7de332cc00072ffa468b2ecfc6512de2532f2d7670822d2f73e82ca4a0512ca42af32c8d6d762b74ad99273c12d92653fcd92534af1a20aa72ef1e2cc11c1ad1ebcd19a8932019a50bc118b351e6177657c415a974df14fc8c910f8615460e21e21a0e150ee20e10540d0db932610d245d2d0bd36efb098d598705fe0fbf05766fd803dc1a48030566b2
  | 5, 1 => 0xddb8521adc0f875cdb65bf16da5e4c5bd98186fad975ad84d70e4dbfd6992361d2116e06d09baccdcf3ed1bfcec1e1d5cd68db86ccf4fef0cbf31a4dcaa5aecfc9bbbb9ebca2d123bb23209fba163ed9b8f02ad8b69b6b44b625d094b42140d0b1ef0574b022228faf998b75af93debeaf8f23e9af38023dabe79f95a866ffeda4e5bfc6a4df081fa2cb74efa1b2f6e6a088bb9f9c776e4c9b820baa992bca7598be4e7192e9897d928514f28e7b76af8c66d6238c0fe4ea8bf7a0a683b5df3e83b4136c82cbbeec81b30a747f3ff5a57d34ae3a7cbc1f9c7bde9db27a8597637868fb9f74da3c88740896d4739c61326fd1cbb46adabb0d688cb90267dfd0b4
  | 5, 2 => 0xff086a48ff02bf8ffed98dd8fed4d303fe7db157fd07f01efaf89e70fa8ee994f995dd3af7acfa99f670e915f4260987f3fb1a1ef325453ef2fd050cf17ef2f6f0b4489bec6eee8cea2a252fe9e1d839e9a3ba1fe93d318ee871798fe43552a9e2147f18e14cef10e0b819dce0a964f6
  | 6, 0 => 0x3f42ac8c3d6e2c573b576e793b388eb53b28c1d23aad941439fe682a395bdeed38ac329b3752c90a37397a4e36b08dcd3654b14c3645a90035ad773a349424f7348c76163478c61b3403a01b3321440530d6ffe2303e70de2f4a9c7b2bdfafac2ba0e59d2ac37c4c29ce8d8626e19bf926cd203e22bc7a4a21de4b0821dbd77a210abe04204879841facb8561f7033c91ebb578f1e8492181e2ba4bd1d9a71c61bb76bd81b5a941e179fa9b714bc681a141d802412a2c9fe117b9b0a115886ef112d08c51119c33210d5e7190f7bb9480d8eb3d30cef9b9c0bf0396e09e86dfb097b2278080c82ca06a6168f05427a1e053fdb7b0514ee4f039291780352024a
  | 6, 1 => 0x7df175d97db73d137cb1d1a97c8fff5c7c1ba1ea7b34c34d7ae4eec4794e7baa7868fb9f7620d9db759fbe6d752ef0a8735d5bff719924807167d63b71218694708ba2836f9af3566eef96c16e9aaffb6dfce96c6c78f4146c512b576bf371d96ab994f26a92ba436a6fe81767dfd0b467cd6ed167243b1366e558d165ea27c3651875ec643bcb12604338f95e850c2e5e2afcce5ac8c95f5929e4ca5916ad9955d9e0475580c95555659c3d514af9c250d3c35450ae33c75014fdb04ff25d8b4e78ab734e481acb4ca267424986315f4970cc8e476ff3424630b0084617139e461675fb460f770545dc8d8144e9196e449ae75943aa6ef0432eb00540f974af
  | 6, 2 => 0xbdc60a32bcbc374bb942854cb8b5244fb716f59ab656a56fb6522288b317d927b2fcac0fae962dd4ae223ad8ac515e29ab6c1705aa0e7879a8b60255a8640d78a848e060a8076183a7a8cba9a58c2fe5a50e284da426fadaa3e855aea3ae2370a3a686d7a37fac28a13a1d499fcb67329fb6d0a99db35b619d8dc9e59cf65b499bc5e50599d71d2298fa57c198f2bb2898cbe07998c5d9dc9812195e9725d84396fefd94958f6af2953d0d7591982b67915af28d8f1eaed38ebfa1028db76d598cef98e78bf6bb2a8aafbc5e8a37eba787659d58855cdd6b84ed1f22840be468836770ce82168d29809264e580538a1c7ffebd7f7f841ff87f3856a27df55b90
  | 6, 3 => 0xff34a24cfd31b98dfaa79ad1fa8c0fccfa4cf9fdf7c23afbf71d06d6f69f542df5a92930f446f352f3adac55ee489718ec8120f5ec224d2aeb7fc965eaf55d81e9287a9ce8457dafe645f105e4de95fbe4ad7fe1e469a3c8e412e5d9e3be9f8ae36264dde35cd0e7e1e8a0f2dfc11148df139509dcbcbfbbdc675858dba82c2bdb854b0edb51547dda4abc94da270f2ed8bda17ad70574bbd6ef288bd628af5ad52245a6d4755d58d3843bbccf99e309cf73437fcf0cd2a7cef53eedcda6609acd9ab2e1ca851d4cc93f6a5cc6cab062c35d1ae4c1d923f7c066cd23c00361f4bfeb6912bfd1519dbe7b9056be046eb8bdcaf761
  | 7, 0 => 0xe9475e4de2354b11ddfd62dfdb303c9fd0d157b6bcaa8a54a7be4e76a2db35a49be0291f983672418151f4be7f7c32bb6bca2ef067219c70578aea254384b52f3c08d0233b576e7914f99a1c14de6d04058fe465058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc201013208040060881848c120120880400c10288040000000304c020060988402c10388058264100800000050001c200c10188060242100a14842010101c401013248040c05100a04062010100c4000a0388040c07100c04c420162988402810388040000001800000040301c4001220480400000012040a201
  | 1 => 0x62880000401000018a20200320404000000080084101001882000001840400620808000a1010001c202002044040042880800c9101000042000030440400608800004110082982402c53108000060080324c8201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x49408551304010149140f38138d30b2892071850c40c2040
  | 5, 1 => 0x65910a70625e75119414538030471b45a11954a0c4617595
  | 5, 2 => 0x6075f65c11e22115558109241669d55f3c94d980835d01f
  | 5, 3 => 0x89004d2c35da0447832991c50494543c180e34c0481c614b
  | 5, 4 => 0x68c04104170105e4d95c480251464105214f8d6057
  | 6, 0 => 0xaaf4d39ae4eb9eab5fb01ae712a069a267d39e69444e5124
  | 6, 1 => 0x9d9645b31aea11f1614eca72b6ab5fc70b297c4b99ba7ae6
  | 6, 2 => 0x5f14486b6716679c19c5b059aac284ee52716eaf0cd39ab
  | 6, 3 => 0x45b2eaeea934ed7e6ac4b01caa4dfa6c071981b1f104068
  | 6, 4 => 0xc6c7ec041baa064cc49d4c01c85641af152ebb0cd30454e7
  | 6, 5 => 0xca6105bc1d134ecc6714199f7e89d97c47d3ac19ae661173
  | 6, 6 => 0xd6eb41159ae7b2c7ea669d6ccabaab10506b9c4b9916a153
  | 6, 7 => 0x1fb857c4073bebc059acc71b2abaea26119d2e16eaf3
  | 7, 0 => 0xc59c59671c71c59671659c71c59659671
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_46 roots_46 7 s ws hint
  | 1 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 2 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 3 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 4 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 5 => checkCutEntry dom_42 roots_42 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 33 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 33 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 62 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 62 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 14 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 0 = true)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 9 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 9 := S_47.noCircuit

theorem low_55 : Lower dom_55 roots_55 goal_55 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff0000, 6, 22)] (by decide +kernel) (by decide +kernel) low_39

theorem low_59 : Lower dom_59 roots_59 goal_59 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 0, 1)] (by decide +kernel) (by decide +kernel) low_58

theorem low_61 : Lower dom_61 roots_61 goal_61 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222222222222, 0, 1)] (by decide +kernel) (by decide +kernel) low_60

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 32), (2, 6), (2, 10), (2, 34), (4, 6), (22, 6), (38, 6), (8, 10), (8, 24), (12, 14), (12, 28), (16, 24), (16, 48), (18, 26), (18, 50), (20, 28), (22, 30), (36, 32), (40, 32), (38, 34), (38, 46), (40, 42), (40, 56), (44, 46), (44, 60), (52, 48), (54, 50), (52, 60), (54, 62)]
def r1sG : List Nat := [0, 2, 2, 2, 4, 22, 38, 8, 8, 12, 12, 16, 16, 18, 18, 20, 22, 36, 40, 38, 38, 40, 40, 44, 44, 52, 54, 52, 54]
def r2sG : List Nat := [32, 6, 10, 34, 6, 6, 6, 10, 24, 14, 28, 24, 48, 26, 50, 28, 30, 32, 32, 34, 46, 42, 56, 46, 60, 48, 50, 60, 62]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [59606464208928]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 2
  | 5 => 58
  | 6 => 96
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfbc7d744dead96cb
  | 5, 0 => 0xffce3ffdff328e7bf2dfe3bde7033ddae5f79a3ee0751500d1fe0a68d081161ecdaf9bd9c938923dc5a642f3c04bb1cbb9dfadc1b8be93c6b6e8ed48af73c1a8ae94dfbcace1ede3ac6df98da29c4ece999a29028e6304858c4008aa8a4ab77588e8f749864e39a98617be1f828e99f2801a738e7e7d28127e7c88e17805be8277dd21ca6f06b3c0694622a262c562405e9626a95d3a2cd05a3862225815664757cb0018569b7f7e5007a29d4abed99b48b25dcc4800edf64719ce5f44489535349b987527bf37c422a0a31b20098efc17c2accb0e910dd50d12b0d205f68a8802e4069401da3e3c
  | 6, 0 => 0xb6cffbabb28a5633b0f3a845ae1cb33dadf05bd0ac1fffb2a76663cca503cea29ec973069eb9aac29e8d53559c0957f79aa3662798532ea09409aec993dd575c8f166cc68c55a9f2862d5f6784de9fd180af3a7a7b304eb176534a6674685c7d7414286771c7f9066b2720b16787a0be65eb53236505540260fd819c5cb7dc245a555809582b078f564d85a35520dbb94d54d3a94d2dc2674c93db9b4c8498174a70dfc046e8793e43f6759243ca1e2542a4d7b041782dc63f2ed2b23c2f2c4e3b0dd7453af0c4b736fc7e4e36c831cd3163803e2d8b32a71f59ad3612a146700fcbd32f0f9f7bc20b5e997d0b281df306c6225405ae739b02588d8000ec874e
  | 6, 1 => 0xfd38dddbfbc51578fa5da689f700df2af6b21e08f6a6e839f67be79df64e657ff18e07f4f115197feff19a92ee1fc0d8eaeccef4ead57825e6b4f896e12a043fe04aa215df8881bcda22578ad9d1d6f1d7c1ea25d54d5e5cd0e595b0ccb3c488c79a7315c6adc8bbc6330426c00b1552bcc137a8b9f95920b9d7929eb9cd01b3
  | 7, 0 => 0xf9219bcdef945754c872f5e8c46b2382b9f5ec8eb88e7d9fb0c2758fa92b7524a4e5cfac9e7b792b5f32b75e4e683ff44a8681083ee011902957f7c71a3d9d9102274ca801faf53b
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa8888aaaa000155415541554155428282828282828284444444411111111aaaa0000aaaa00015401540154015402828282802828282c444444444444444
  | 0, 1 => 0xa0a0a0a0a0a0a0b414141410101010002a802a802a802a800000000055005522222222222222220014001400140016828282828a8a8a8d555555500000000
  | 0, 2 => 0xaaaa000aaaaa000b1101110111011102aaaaaaaa82828285550555055005500aa0aaa0aaa0aaa0b55555555540154028282828282028200000000055555555
  | 0, 3 => 0x22222223555555551111111222222220000000011101110111011100a0a0a0a0808080951515151515151520202020202020204444444444404440
  | 0, 4 => 0x222a222a222a222b5554004555540046aaaaaaaaaa82aa85050505000000000888a888a888a888a0000444400015556aaaa2222aaaa2005500550055555555
  | 0, 5 => 0xaaaaaaaaaa88aa891111111110011000000000002828282d550555044404440aaa0aaa0aa80aa8155415540000000028282828280028005554555455545554
  | 0, 6 => 0x888888880000000141414142aa02aa02aa02aa00011001100110011aaaaaaaa8080808155115511551155102828282800000005555555554545454
  | 0, 7 => 0x8888888800000005544554455005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc214440c20404
  | 5, 0, 0 => 0x2030806d4309a65052032cf35520c215852170850143085590554350201480d300a5483091014308029050c200f31480ce00d50c214b31480c22ca520308901481c60805
  | 5, 0, 1 => 0xc609641480c60a7522608501650c290052030858d480850225487085015284214050e00803d4300f35050e00852d4308575f578315d354314b350520308571520c26995
  | 5, 0, 2 => 0x203b0201480c60a35943a8201520c23805203ac201480ea0965217080294308e010520369935434c20105203182715e0c609d50c608b41650c2a40521718201480e80965
  | 5, 0, 3 => 0x20309629550e400d548308b3d4308b3d052030a3294380500c5203182616f0c216e520714035430a402d5
  | 6, 0, 0 => 0x80c22cf5203182900620314064d62030852d0620318201d62030803f1648308500c620308501f65480c500d67880c500d6203a0214060c6085010620316400d6c080c2140648308500b60080c23805
  | 6, 0, 1 => 0x203c8214b62031402cd60120c214b50030803d054880c200f6203a06080601e0c215d520368500d60030852d059520c214065480c608067880c608064880c214b62030803d06bc80c214062035021406
  | 6, 0, 2 => 0x9480c2140620318200b6203182016620308500a6203182680600308500c52031aa08060f208501060080c200a548308500f6203182019620308500c60c21403d06203c8200f60120c200f54830850106
  | 6, 0, 3 => 0x80c03cd520314035064830859006543085010678308501060080c52cd548308501d6203d4214060080c269955480c200f67880c200f62030850346cc80c214060080c215655480c214b67880c214b6
  | 6, 0, 4 => 0x80c608b5203e0214060080c6096520308502d60c214043760c214065069480c6080600380214052031403cd620318200a600314035050081c21405483085a4064950c214060c2140436649e0c21406
  | 6, 0, 5 => 0x20314074d620318200f60031820105bd20c2140648309a14060080d308050c21402d067880c238060150c2900520318214b62030852f9648308502e620318215660c2685010620318201064830850196
  | 7, 0, 0 => 0x203c8214060120c2140520308500f600308501054880c214060080c200f520308501060080c214b520318214060080c6080520308500b620309a140620308501960080c500d55480c214067880c21406
  | 7, 0, 1 => 0x203085900620308501d6
  | 8, 0, 0 => 0x80c21405
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0cfc307ffe1fc3f370ce14189fd1f00fc1007901e03f34f39f419606e
  | 0, 1 => 0x323cc7fe6c0183c37f0fe001f83f5f34fc88001e03ff373fe3ffe0040
  | 0, 2 => 0xf00fc17d0640183fff0ce1ffe07c00f23fc7fff81f03f360cc0001ffbf
  | 0, 3 => 0x4fc8fffd81ba8300080be6879003230077e6f99fa83200c14190060
  | 0, 4 => 0x5f37fcff80fe0c7fff0fe1f9a0040a0cbc3787981e7fc33f0c01e5ffbf
  | 0, 5 => 0xfffb3f750600100000f31ffff0060fff83f07ff80103f340c81fffe7fe
  | 0, 6 => 0xb017000618c2bfa0fc0a029811fff803057f59fb80c80001fffe67e
  | 0, 7 => 0x17cc00015fc07c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffcfe8467c6bfdb3230ce54b8cd08fa0fe8067c6be1332053094b962fe
  | 0, 1 => 0x3373cc6e64409c8c1ca0f600000725a34e80983940273231ee5ffe5009
  | 0, 2 => 0xfa7fe84c2c48bdbfffacf79f1af84fffffc6fffffe373230ce4001aff6
  | 0, 3 => 0x46807ffdcbfe97080109408d003373846f6e79bfa12204e54b962fe
  | 0, 4 => 0x7a76e84fd1ff407fffffff9900000b5fb97f80180bdfff3ff199f1aff6
  | 0, 5 => 0xfffffffd2e58a3000053099f122f6cf8d7fb67c000033230c01df9effe
  | 0, 6 => 0x917b000619cb3e35fec2061001fffa93df7e7bff8cdca013ffff6ff
  | 0, 7 => 0x168c2003df9ef8c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 58 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 58 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 58 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 58 then wireAt i else 0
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
  | 5 => 148
  | 6 => 257
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x6eca3d306ea208236cd24b756cb2a1916c007be76ace96a36ac8e4b76936b51668cfb52863f20c2a611079bd5e94c90a5c9d736c59857ed8596cacad582374d45778a2c0535d344d52149e2751ed7773514bd80350253b184e683ff44aa3a3bd482203a645eea14b4461fbf540e74bdf40bf71083f6de0e93e109a693c8119353885561234e58cba32fafaa630763b37300ad86e2def36912cf08da32be634df29afe9d128442205255adc75233f3a981f37c7101a3d9d9118e1198a18044fc916544bea12c7f420118e0b63117fa3d50e82ed720e311d910c99170a0961eba608022d1005dbbfc9044b6ec0038ba2ac029010a002134f5100ec874e0005d9e3
  | 5, 1 => 0xd7a932b2d4f2824dd0ed21dfcf886266ce85b9cace5bb87ccdd84168ccb3c488c941f8e3c80db6dbc5ceb85ec46b2382c3abbc83c37c78a7bf75ace5bcff779bb9cfb1bcb94478c8b88e7d9fb6da1d6bb5ae107cb448b408b0b1d2e0b099661ab0183ee1ae78f4b1a9977e7fa92b7524a5f7b527a562a871a36f8fab9f3174549e7b792b9d670bbe9a347604996b274d990929c998532ea0981cae8d953aaa9e934d38a792cee96f92b70fc591f464029070b0a2902ee17e8f1df8f58a0a2173895e04bb89216adb88d4d53888894a5a863e8df183706a1581b8aeee7fbaf07a7a27641179fafc4078a42ebf750af48174113bf97398834c6fe1c4fc6ee2a9f6
  | 5, 2 => 0xfd5b9757fae52918f6afbe03f6a6e839f46b2b74f330271dedef289ced4f052aeb0d24ade92639b5e7c6de11e4537499e45101a7e11833dfe0599904ddc220e2da584b0fda385e5fda22578ada0b6292
  | 6, 0 => 0x38eb2da8389af75a38289a4e364db4603607d9b835c232b434f514373484217c3430462c33f562683330c95131ccba4d31c95a622deafb612d4f1bbe2bcc83902b3a08d429fd525229e206dc29186e5427dd5e9b26d2e27b24f7bb4a244abdba22dd9ca4226651e722448be91f7c0f2b1e20ac6f1e19899d1dec13431b56082419b565d91943b97d193ce34517b655ee1704c3d613afef9c13804650133c174a12f1c33112461eb011b6feb8106662df0fda308c0f0569e00df60a700de22c090d603d620d4f12330cbc72200c99170a0b1203990a421ed20838bf6e07715fa3063a4c6c0516052004ef2b30040787cf02587f5e0247aafc00d4ada40043396a
  | 6, 1 => 0x8659eb508634cdb6861b12ef85fd3e0484dfda798176b975804502607deca0477db42a847d1800dc7c4ebb707b62296b7b4d420b7b35d1fe7aa9ae6b725c78906db4f8616d4e52e86cd73de56a90c1b568e5567068cf341767f6157266a0421165007d2a64ec89ae6304fc6862872e25616ad6cd5e0f38715dce554d5c4358d95c0cc67b5c0800fe59e50cbf586bdc58581a250b547c4b6f5468780953daa5b84e0866dc4ce1e6e64bd84eaf4b4bde274ad47ae34a8681084a7d49104822e58747fdffd54563143145093d40445e367d429731b74236b40841add2ab4136c7c440d4c2e94082b7d03f3ca5fc3ea55e613da600453d8f87223a7cbc83392bc1a1
  | 6, 2 => 0xbcda4e93bc7c23c6bb3a59e8b9f5ec8eb90b1695b89ae6efb81aee53b6cb362eb6ae9b28b53f898ab378d4a3b29a675cafb786ceaf93ea70af3f809fad39bea2ac1b3a35ac0abd46abd77041a9ad1fc7a962e3a7a7cf9ddba5170262a4e5cfaca48f84a6a403bdbda3a24136a339ffb7a306559ca292d48aa1bc92ada16944b8a13cec62a02e17639f91547c9d5a66e79bf2f7f89b89bde999ffdb2c99ac4388988dc7ea98029d5f979de81295b3f9e79560467f9426efe893787a54915cd87790f8d48d90cb0ee88f4fdf338d99ad0a8c8fef7d8c44c76e8c26b56e8c218fa68b32a04a8b03fdee8ac78e468973a60388f4a6bf884a4a0587271ee186b9d330
  | 6, 3 => 0xfdfd34e7fda217eafd3520a9fc7971e2fc0dce55fafa2682f8cb3ae5f89ee378f70f6671f66b0519f5f6e56df5584717f4d7710ff34d38eef2919e79eea04230ed2bffb1ea4e3e79e84d7c5fe7de3c41e797c824e718df22e707fc9ee58bc701e55f6f94e3fe4f6be3e22931e36f554fe3289260e1607d66e106bd8ae02c2911dde55a01ddd7c22add689e26dc861626dc5800a5dc4a21ccdb726faada3f6721d88a11b3d86d9421d70f1a9dd6177c6fd4191629d2f8d1add20faa09d20ae48cd0c273b1ccad6bd0cb100c80ca7f2efdca0de3f7c8386f57c7a31cb7c62e3ea9c5ea55e1c3c15dcbc328de13c17fe893bef230a9bea2891abe66fc16bd4a6355
  | 6, 4 => 0xff679eda
  | 7, 0 => 0xfd6d7d12f438b0ceeffd9163e96adfead1229a47a21300479c08994085d3f3cd8159b5297d2307bf616ad6cd4a759e8420b8053b1a38d81412ad22850c99170a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x82182402020188052203100b14c4201091924020010040d0a07100848852016480c4030532480608609018180e201809924020602880502071008080a20100004206850088041407100a040620120880403002148050201100800000010000000a0003840c0000001800061030000000091038804000000100000004
  | 1 => 0x18a202003044040062080800c1103001022020010440400030808000e1010010a2020000840400200808000a10100192202d12148058260100c048520100180202c90088040407100a1406201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x5031134841c41d140f38d30b288280189207185103081040
  | 5, 1 => 0x2046851c170518f1db0ce10a60a1c005a6581825c300d595
  | 5, 2 => 0x84449a69a3e20033da3c06418401832031207de20e0d974a
  | 5, 3 => 0x1c6621540460e695b84118600634e15e2a408435468f8cf
  | 5, 4 => 0x451446c53d84036877c515919729d
  | 6, 0 => 0xb6c16a14016aac504822aa01185a48a05181141045067145
  | 6, 1 => 0x1edbc016b9c706ab6bb2ab00ae7b2ca08ac516db80b05b6a
  | 6, 2 => 0x16b9c0a05167b2e0c802a031b27140ac1beb205aed9f0167
  | 6, 3 => 0xcc73edb4014816c233ab2031b6c1431632011daa85a07205
  | 6, 4 => 0x9c6aedb07b47207041b27a051c4a80b6b0c70c3a2a9ec00f
  | 6, 5 => 0x14002d1c0bad167a4fa01133a85be8b271ec3c10c5029ab2
  | 6, 6 => 0x1ebab1aa30c716b1050e31670c6045067aec06aac8ac6144
  | 6, 7 => 0x1289c31450c0a2cc4114f140140b6d203b73cafae822b147
  | 6, 8 => 0x8
  | 7, 0 => 0x205208208208208148148148
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 7 s ws hint
  | 2 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 3 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 4 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 5 => checkCutEntry dom_30 roots_30 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 58 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 58 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 96 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 1), (0, 32), (5, 1), (9, 1), (2, 3), (2, 6), (2, 10), (2, 34), (4, 6), (5, 7), (22, 6), (38, 6), (23, 7), (39, 7), (8, 10), (8, 24), (9, 11), (9, 25), (12, 14), (12, 28), (13, 15), (13, 29), (16, 17), (16, 24), (16, 48), (21, 17), (18, 19), (18, 26), (18, 50), (23, 19), (20, 28), (21, 29), (22, 30), (23, 31), (36, 32), (40, 32), (37, 33), (41, 33), (38, 34), (39, 35), (38, 46), (39, 47), (40, 42), (40, 56), (41, 43), (41, 57), (44, 46), (44, 60), (45, 47), (45, 61), (52, 48), (53, 49), (54, 50), (55, 51), (52, 60), (53, 61), (54, 62), (55, 63)]
def r1sG : List Nat := [0, 0, 5, 9, 2, 2, 2, 2, 4, 5, 22, 38, 23, 39, 8, 8, 9, 9, 12, 12, 13, 13, 16, 16, 16, 21, 18, 18, 18, 23, 20, 21, 22, 23, 36, 40, 37, 41, 38, 39, 38, 39, 40, 40, 41, 41, 44, 44, 45, 45, 52, 53, 54, 55, 52, 53, 54, 55]
def r2sG : List Nat := [1, 32, 1, 1, 3, 6, 10, 34, 6, 7, 6, 6, 7, 7, 10, 24, 11, 25, 14, 28, 15, 29, 17, 24, 48, 17, 19, 26, 50, 19, 28, 29, 30, 31, 32, 32, 33, 33, 34, 35, 46, 47, 42, 56, 43, 57, 46, 60, 47, 61, 48, 49, 50, 51, 60, 61, 62, 63]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [60710285541633]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 27
  | 6 => 259
  | 7 => 351
  | 8 => 108
  | 9 => 13
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfee7462cfe541ddff835779af7538ac9f0a2df9eee4aec39e7520f21d08e7168c46f6a60bf341357b9e79f45b70116c39a10652e9929b0f68ca952f38851185d6e49eecf5e78cab75ca4c32f597989bb54bd325c52c7bb295210ebb8379e95fa1efe1ca11556ecff03a091f1
  | 6, 0 => 0x36aedcc2358aea003584bf7b3229514831f0f7d52efd3e7b2e8badf92e85ce522db381782bea22bd2bb6cbe22bb1855c29241eab28d19e3b2832dd212831547b26e68c4d266a57d02451a49823d6319c22d3ad442215f9ef20aec8c0208907101d093c711cc77e8a1c1798851b7521f91b71c7911ae3bd8a1aa5b6a719c8292018f261f118b964ee1862568a1772f976162cdb0716157d2215594295147bb50e14347d041418449113cf5a9712b435d81267cad010a5e18e0fdc68f80f6b2c8f0f2f06dd0e0506ee0ca3b5de0c9594af0c1d14e10c0b13470b6ab28b090fac61079b3beb06beaf0c061e3e7904f4bade04de97d802b65da9023ad7340196fffc
  | 6, 1 => 0x784c3d10779d5a257728179476ccebb37630cde574bd72a17470195e73e2e20b72e7ea4d7168e6e26ebd04b46e619e266e40b82e6deeda806d75190b6d36bf876c28c6d96c2847b169d11ec669aae4c8693ae82c66bd69a4669d56d6653d02ea62adb87e626037726088fdb25f5f3f785e8863425d9824395ce88d1e5ccd1ac35bbe8d2f59401c5058c5aa265885f39b57f8662e5613bb7d556aff7d555b10cb552c51d25522ce4e5478354d52703c9c512c932a50c7476b4ef8486d4ca4adc64c56deed4860e0a8481eb2b5481d910d4819789f46e2222246cbc3c2465d31f045de52a445c24fd03ffc13d03d67bafa3afdbb483a1b37d03863f5b336ee760c
  | 6, 2 => 0xb54a2569b362c6fcb241c4d4b02ed5acae4283f3ac115fb3abbed6b9aaa6caceaa7c8eadaa60dc04aa0499f4a99a0488a8600a60a74568a1a3fd2a2aa36aaa15a2f32437a270cf02a0f3d190a01517ff9e7e89759e54996d9baea41f9a5e34079a5d99dd997f7bd8995a037b97ca8a0a966103b895d838f695b93ba3954d702794e49265931fa40892e854ae9141205191148fa690cec6708e4b025a8de4435a8cec81db8c797f858bab55518b33be0e89df050b891df1888845c50787d4c957874066d886c1d05b8663a04b847260f68178cfdc813d59b5801cb2438009d9857fbd12897f25ece47d0533e07cd4e6367b8a67cc7b3fea0b7970bf0b790665c5
  | 6, 3 => 0xfd6320d8fcf4f6f3fa908abff9e5f1bef95df659f7be2035f796b9b1f5de09f2f3633c9df27f012debcaee61eb9cda82eaaa6f72e70bc314e63d98e0e569d041e52e7169e47e5c63e3244bbde24322c2dfa9a7cedcd40feedc13f3e1da9c1d14da27ac40d8218f21d7cf0fa9d7ada082d7970db9d6d08964d61cab5bd3e52002d2612c70d11f41cdcf4fb630ce0e7390cda09992cd9f10eccc443e36caffdeadc9bf6109c95b6169c943ee0dc8429993c839097ec8373744c7add498c72a454cc6bb0a68c6ba8b40c61c8531c3873d69c2ec5b4dc276f8e2c25c1d85c13feae7c0eddbbfbde63daebd91f716bc3b0446bb39cc6dbb291054b8eecbd5b64ab510
  | 6, 4 => 0xff17472bfe847064fd66229f
  | 7, 0 => 0x298901d729869b9c26ffdd6726b369f725c53729246a0b8a23a8da9421bc88db20efb89120898638202b42ec1f8fff7d1f2f304f1ec8714f1e86453b1d7e9edc1c59986f1c1798851bb968751b6db4001b1a2c101adeceda18f0e8f3187a62a61747ce4015ecfbf515ead3ea14fa31c514d1b9a314723660146dd67813a474e11332ca0112b435d8125afc0a1231b3c51210978f11bd9242112b78ad10e1908a10cedd0110a58657107eac71106946240fa62cf90f9dba6c0f5c1be50e5c2def0da2053a0d0bf7290cd4b9870cd408630c8c3c3f0b951c780b86960f0b448ef20a3edfed090dc38007b1793c073ecf1f06beaf0c04713aaf03e8aec700cd543a
  | 7, 1 => 0x4d3699634ce69ba94cd1a7f84cb8f4624ba07d3a4a6101834a117e8248f220d548b7e81146e0997c465d31f045a94df54266f78e4233a0b3418491fc403e738d3ffc92f83fe79ec03efb16aa3e2424c43df0cde93de433ed3d51cce33d0a51123cfe27c93ce72ca13cd566513cd54ec73cd4c8553c257eca3c1fe1e43b8f30583b85cc093ac149d03a12897038a459d73897bfdb3816f1a837c4352237b032a836dc39d8363957f735c227fb354159c834bde41134b9efcf33be834031f0f7d531046c4930e8eb603039d3cb302f8f992f4bad9f2f2c01812f22655a2d8663ca2d5d0d202d59f7b92cb9c5f12b4cdf842a8f78b02a7f6c9629f4eb2e29c4b9f8
  | 7, 2 => 0x8351b4d682b749258207c0f081beaf3b8184055880df13397c723b297c3ebace7b81fc207b549f0a7b28e447799ca349798c309f796d3e7d791888ca78d9e7977470988673277a4e72f2a6a472e868d8707f3f84702cb76d6f68f40b6cd7fb416c85efd36b38251d6b2fb78869273a4168eb047d670f757665f7a9dd64d8cc1864883e936466376f62bc4791612d71525f16df6a5ece753b5e9b16cb5d9e76695d6fd37f5bcfb5ce5b5f97c95ad4e5825a27dabd59d8d2e5594ea2b9578a7e9756d3c2555643a3e95588717055506f105498b4a9543ef89953817aaf537835ba52fa4ac95202b61350b3e63f50af34d550402a7e4e3815b14df51dde4da5a56a
  | 7, 3 => 0xb75d7ca4b6c2e426b5b461f1b50b76ddb246a08cb2110892b1d2b0c0b0caea23afae5fc4afac9c5eae97bc72ae7a07f8acddd889ac87fb7cac2c6b7daba47018a89b05bfa862aa31a7c8dcf2a79b7fdca7916477a696c2dfa66aaf8fa4f34512a34e91ada317fe4ba172dd0ba14a4ecda042666ba02ba446a000d5f69fcdc2749f6427a59f3cf6599f34c50c9db37cd49c0207db9bafd4dd9abebe1d9abb8b6c9a4a830899e850fa98da3cfd988c46bb981973e79729b94e958ffed79555eef7941aa5cc91f0218d919f5cdc90f1fd3290c91a568ee0ec858ec5f6a58eb3be838c833b648c2a4a5089a6114a89947873898f820a893f524a84599d3883f2de38
  | 7, 4 => 0xebcaee61eb897956eb5b5de5eaaa6f72ea59e197e9f6ac67e97f7c6be934efcbe56a4f69e4226552e143b83ae0b0c46fdfda1b02df6e211fde0db03bdd4fc2c2dd498cb4dc633736dc49f649dbf54096db1817fada2e87d5d8fa7db5d8d2b3a3d7bcbfb8d758eff5d5e6e299d4be5a12d403029ad3953c53d379eceed36d52f2d1e8c232d10eeb0ed097bb12cfed2907ce9c234ace0e7390cdb9bdddcd5604dbcca0f096cbe85125cabefafcc9fb379ac85bf6e1c7183362c6936dd8c60ea00fc44fb3e0c1b1a64ec12724e6c00e3379bf5270e8bf033fcebef87afebeaa4635be31cb13be1300c5bdd67ff4bdb9c6f7bcf9ed34bcbe7409ba3f7614b9baf8dc
  | 7, 5 => 0xff58e3f3fec26831fabde7d5fa6d2324f8e5f22bf845c063f8456696f776f8b2f642186cf5ad2c0ef42435d0f3de2b6cf3b4d4c2f36c808cf23f6469f1bbfcddf1af0ba7f0a48111f05e0487f0260227effd6bc9ef8deeb2ef7da2e7ef1b4214ee5fdd46ee570dc6ee2b9d1cedecc577ec61ae47ec55144bec31a06b
  | 8, 0 => 0x97e4107292a93537924276378fd39d578e3bba558c7501948b02f4388ac1d32887ec3b488704d3d185b3ccb18000379c7a51c30470e422b06e04382c6bbf6b7e684ad96a679e3ab863d8096f63a0070f61d112ae60c081b75fecffb25f037e3e5db7a25f5cb7917b5a0f56b159e1f99b59a57c0a555e780a545907f8532b31af52143c334df64e9c4b43cfa04b36c4a0479c68b646f3f1d646e757da449d41de4488eff64411bffa43cfd02240fa38423bec8b093bd5fbc9386dc675382614fb36a016f73661bf2535982e95340528fa3070b0a92eb8b4e829ac8396292e66d9256df40d21f40ce01f1e750019e4b47717c2485d08165c6807695452022dc36b
  | 8, 1 => 0xff7d1322f542c7dcf1419069f02aadacef2e9b0fece046c1eade399aea5d6b67e604fcffe3cc9162e34ae608e2760958dbcf7b96d175aa0ecd52d7cdcb3762b2c98e47ffc613a061c5eaeea0c58557c3c4a175c9c4782d84c2afbfe3c1645d2cc0a2a7aec060a091bf1a8222be2c3e52b6c414e4b5e0fc76b19e29acaf99e6ccae46b11dad8c8e58ab7128a0a8fa3d0ba888922ba837e8f9a624a52ba5fb4e819e9b8e0a9a79e24f993e76f198e639c8
  | 9, 0 => 0xf92dd199f61649e1eab44034d43a869fb749d50ab4743d2a77cbd18262a89ff7608d2adc5b40b6ca44efaef63d084ce70efe0b3a
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff0fff0fff0fff0ff05ff05ff05ff05ccccccccccccccccffffffff00000000ffff0000ffff0000ffaaffaaffaaffaaff00ff00ff00ff00c3c3c3c3c3c3c3c3
  | 0, 1 => 0x333a333a333a333affff000fffff000ffff0ccc0fff0ccc0aaaaaaaaaaaaaaaa000f000f000f000f0f0f0f0f0f0f0f0f00000000f0f5f0f5ffff0005ffff0005
  | 0, 2 => 0xffffffffff00ff00ff00ff00ff05ff05cccdcccdcccdcccd333c333c333c333cccc5ccc5ccc5ccc53c3c3c3c3c3c3c3c00ff00ff00ff00fff0f0f0f0f0f0f0f0
  | 0, 3 => 0xf0f0f0f0f0a0f0acccacccacccacccacccfcccfcccfcccfff00ff00ff55ff55ffffffff0f0a0f0a3333333333333333fffafffafffafffaff0fff0fff0fff0f
  | 0, 4 => 0xc0c0c0c0c0c0c0cccccccccccc0ccc033323332333233320505050505050505ccc0ccc0ccc0ccc00003000300030003ccc3ccc3ccc3ccc3ffffffffff0fff0f
  | 0, 5 => 0xfafafafafafafafa3330333033303330eeeeeeeeeeeaeeeafcfcfcfcfcfcfcfceaeaeaeaeaeaeaeac0c0c0c0c0c0c0c00005000500050005cfcfcfcfcfcfcfcf
  | 0, 6 => 0x3f3f3f3f3f3f3f3fff0cff0cff0cff0c333f333f333f333f1115111511151115ffff0003ffff0003babababababababaffffffffffaaffaaffffffffff33ff33
  | 0, 7 => 0xbbbabbbabbbabbbafff3fff3fff3fff3ffeaffeaffeaffeacf8acf8acf8acf8affffffff30303030fffffffffffafffaf0f0f0f0f0a0f0a00000000000ff00ff
  | 0, 8 => 0xccc8ccc8ccc8ccc8fefefefefefefefec8c8c8c8c8c8c8c80000000000550055ffff0c0cffff0c0cffffffff33303330fefafefafefafefa1515151515151515
  | 0, 9 => 0xffffffffff30ff30ffbaffbaffbaffba000c000c000c000cffffffffff05ff05001500150015001500550055005500550f0a0f0a0f0a0f0affeeffeeffeeffee
  | 0, 10 => 0xfffcfffcfffcfffcffff0000ffff0033ffff0033ffff003333333333333f333feeeaeeeaeeeaeeeafffefffefffefffe0303030303030303ccccccccccc8ccc8
  | 0, 11 => 0xfafafafafaeafaeaffff003fffff003fffffcccfffffcccff3f3f3f3f3f3f3f330303030303030300000f3f30000f3f3ffffffffffeaffeaf0e0f0e0f0e0f0e0
  | 0, 12 => 0xf0f0f0f0f0e0f0e0ffffffffffeeffeecccccccccc88cc88cfcfcfcfcf00cf00cccccccccccfcccfffff0011ffff00113337333733373337ffff000cffff000c
  | 0, 13 => 0xf0c0f0c0f0c0f0cfffffffffffcfffcffffffffffccffccffc0ffc0ffc0ffc033333333333033300000000000050005ffff0000ffff000ff0f0f0f0f0f5f0f5
  | 0, 14 => 0x33003300000000000f000fffccffccffccffccfaeafaeafaeafaeaff33ff33ff33ff330033003300330033ff30ff30ff30ff30ffc8ffc8ffc8ffc8
  | 0, 15 => 0xf0c0f0c0f0c0f0c0003f003f003f003ffffffffffff0fff0f0f0f0f0f0c0f0c0ffbbffbbffbbffbbffffffffffc0ffc0ffafffafffafffaff0f3f0f3f0f3f0f3
  | 1, 0 => 0x11001100110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x17031c050a517031c101a50403000c1151b0301101a5040e191805517031610055040307061550403010c1450403011013504030c12115040301100f5040e0d010c5040306050b50301050a0950408070605504030201005
  | 5, 0, 1 => 0x4030701135170301000c5040307010f51b03011a0a5040301210c5040307011e5200301051f50403011e0b5040319181d5040302011251703010c125
  | 6, 0, 0 => 0x1703011005326313003011005600040301000c50403182f050b604031901230a6040307012f2e60403020128276170301102d0561703012c2b2a60403011005296170301280c276170301260c0a60403020110256040307012324604031907011d6040301230c226
  | 6, 0, 1 => 0x403012f1d0b63b030201101a63a1703013905603012c2a0c3860301102b053860403101a241161703012c0c37617033610050c60403010c350b6040307010534604330701050c6040301230c0b61b030110050a604030701321a604030110152960403180c1a0b6
  | 6, 0, 2 => 0x40307013f2e617430110050c60403190110256420301100c1a604030701412360403100540116040e1901100560408020110056040301103f1a604033e010c2e604033d01100561703012b050a6311703012c2a60403013c050a6040302012c3760403023610056
  | 6, 0, 3 => 0x40307012f1d60403070123346040348011047604031901102e6040307010c356040307011a24604031907011561703014610456420307010c2e60443050c0a1160443020110056040e0110230c604031901230b6170301101a44604030610052960403011023296
  | 6, 0, 4 => 0x17031c10055040319070135604034e01100560403011d0c4d6170301102d26604031907060560403012b050b6040301101d0c64c17030110056170301050a446040819011005604030110054b604030701054060403012c2a4a6040319011a0a60403011a0a496
  | 6, 0, 5 => 0x31300301101a603012f101a3860403012f102560455012f10056040e01100c1a6040302012a516040319011a0b60004030706055170301100c546040e012f10056040301101a29604030153050b604035207014761703012a0c5161703012f105064f030110050c6
  | 6, 0, 6 => 0x403070147296040807010529604033d01101a60403020110156040110050c5a659170301100560403012f102e60403190158056040357010c356040e18050c0b63b0310050c11617560110050c61703012f1a0a60403012f230b617030110321a604031901101d6
  | 6, 0, 7 => 0x45501050c0a60403571901236046001050c0b61703015f1005603012f050a38604030701053f60408012f1005604030153230b604033d012c2a6040301050a296040e011d0c0b604330110050c6045e0110050c6045d0e010c0b6311703011050604035c0c5b116
  | 6, 0, 8 => 0x170301100540604033d01050a60403010c2e0a604030236050a6040301103f2e60403010c352e6040e0718050c60403190701616040301230c2e6170336050c0a6311703011a0a6040307012f35642030701050c6170301101a2463b030701050c603010c1a0a386
  | 6, 0, 9 => 0x4600701050c6040307015335603011005243860403012f101d6174301050c0a63117031c100560403012a0c2e60403015c0c2e617030110051f6040e07011d0c6045d0e07010c604030201470a60403012f1a0b60403190110156420301100c2e63120030110056
  | 6, 0, 10 => 0x40319011035604032c2b2a1160403280c2711631170301670560403181d0c0b666170301106560403011a0a4a64f0301100c1a6030164050c0a617030110630c60403102b1a11604032c2f2a11604430201050a604034e01101a604620201100563a17030110266
  | 6, 0, 11 => 0x403070115296040e01230c0b6040307012b1a604032c0c371163b03100c1a116040357012f236040352011047604031901470a6040336050c0b60403011d230c60403100532116001b0301050a5040e1901050b617031c10054463a170301101a60403010c2e0b6
  | 6, 0, 12 => 0x4030110472960408011005296040e19070105604030105240b60403070105326040307013f1a60403570153236044310050c1163a170301050a604030701531a60403012f10156040307181d0c6170301681005604030201106160403011d2a0c604032b050a116
  | 6, 0, 13 => 0x1703015c0c5b6040e0701230c604030110053f60403011d0c0b604030706052960403070123296040301101a4963b0302011005604031907012560403461045116420307010c1a6040319012c23604030736050c6000403010c12504031901470b63b0307010c1a6
  | 6, 0, 14 => 0x1703012f10266040319011d0b6040318230c0b60403070146456040e010c1a0b6040e012f050b604033d0110476040319011061604430701050c604031918050b617690110050c6040302015c5b604031907012e6040319012c2a642030110050c60401050c0a5a6
  | 6, 0, 15 => 0x170301100c6b61703012c2f2a6040e07012f056040307011a29604032f1a0a116040310321a116170301050a1f6040319071805617030110056a631200301050a6040307011d0c604032a0c5111604031901050a6040e01101d0c6045d0e01100c60408190701056
  | 6, 1, 0 => 0x3a17030110506170301102b1a6040e07010c1a6
  | 7, 0, 0 => 0x4550110050c6040307010c1a5b704036c012c050c700040301102b1a60403570105230c717030110050c5b70003012f1005386000403012c2f2a600040e0110050c6040307012f054570004031901050b6040307012f0524700040301100529604030701462f05704030701230c0a70403190701052a7
  | 7, 0, 1 => 0x4035701050c0a700040301230c0b60031170301101a66d170301100c1a7040319020110477040352012f10057040370012f100570403020110055b7001703012f050a6040319012f050a704030110050c6f7040307012f101a76e17030110050c7040319012c100576d1703012f10057000301100c1a386
  | 7, 0, 2 => 0x4032f10052a1170004033d011005600040301100c2e60403710110050c704035701052a0c71703012c102a0c700040302011a0a6040e070110050c70403100c1a0a1170403190701050b7000403012c2b2a6040307011005297040301100c1a2e704032f10050a11700040301280c276001703010c1a0a6
  | 7, 0, 3 => 0x4030701230c1a70403750174100570403102b052a117040307012f0523704037310050c727040310050c51117000403012c0c376003b0301100c1a604030701230c0b7000403020110476040302012c102a73117030110054470403102a0c1a11704035c100c1a1170403190701051a7000403011005326
  | 7, 0, 4 => 0x40301101a4a604036c012f1005704035701050c0b7040307010c1a0a70031170301050a60403190110054576d170301050c0a7001703011005246040319011005247040307012f050a70403012f1005297000301050c0a38604031901461005704031810050c0b704030701100c2e7000403012b050a6
  | 7, 0, 5 => 0x40302015c1005717030110050c76704032f10051a1171703011028050c71703012c100c1a7040307012a0c1a70403012f1005727040307015c0c1a7040301101d0c0b71703015c10050c71703012c2f10057040307012f052a7040310050c371170004430110050c604036c01100c1a700040307010c356
  | 7, 0, 6 => 0x403190110476040307012b052a7000403010c1a0b6040328050c0a117040302011028057040302012c101a704030701050c51717030110050c77704030701530523717030110050c27700040301461045604036c012c2a0c730170301100c1a7000403012f050b60403052a0c0a11704036c01102b057
  | 7, 0, 7 => 0x40307010c1a0b70004032c2a0c11604031901100523704033d01102b057000403102b05116040307012f050b704030701100524704030110050c22704033601050c0a700040319070123600040301101d0c61703011005260c70403050c0a27117040302011005277040375012c2a0c704037501102b057
  | 7, 0, 8 => 0x403017810050c7003a170301100561703012c050c0a71703012f100545704030701101d0c7311703012c100571703012f10052470403190110050a7040307012f051a704030110050a497170301462f1005704036c01050c0a703012c10050c38704031907011047700040301050a4a604030701050c377
  | 7, 0, 9 => 0x40307012b056040357190701057040302012c052a70004035701230c6000403012a0c51604037b02011005704030201101a5b77a17030110050c71703012c052a0c7040301050c0b4d70403190110052a7040302012c050a70403790201050a70403050c1a0a117170301100c1a5b7040301050c0a727
  | 7, 0, 10 => 0x403012f104760004031907011a66631170301100570403012c10054a70403190110050b70004030701530560403570701230c7000403012f1a0a604030701050c2e70004030110321a600040306011005604037101100c1a72017030110050c7040319480110057040319012f10477170301107c050c7
  | 7, 0, 11 => 0x40375012f101a70403521907010573a7d1703011005704030201101a0a71703012f10052a70403012c050c0b7170301100c1a0a73a1703012f1005704030110230c0b700040307012f236040301050c0a6f71703012f10050a704030701050c4d70403011d050c0b70403190110051a704033e0701050c7
  | 7, 0, 12 => 0x30110050c0a38700040e01050c0b600040307015323604550110050c7270403190701054770403020110055170455750110050c70004032f101a11600040301100c356170301102b052a704030201102a1a717030110050c51700040301101a246040302015c101a7170301102a0c1a71703015c100c1a7
  | 7, 0, 13 => 0x44301050c0a61703012f10051a7040302011005377040319070105297030110052a0c38704035707010c1a704030701100c3573a31170301100570017030110260c617030110050c37704035707012f05704033d6c01100573117030110050a7040307011d050c70004030110054060403480201101a7
  | 7, 0, 14 => 0x403020128050a7000403017410056040301100c1a0b700040307012f1a6170301050c0a27704030201052a0a7040310050c5b1170403012f10050b717030128050c0a7040375010c1a0a7000403190110236170301052a0c0a7040375012f050a7040e0701050c0b73117030110052a70403190201101a7
  | 7, 0, 15 => 0x40302012c2a604030110050a4a704032c102a0c11704031907012c0570403480201050a7001703012c2a0c6000403012c230c600170301102b05604031907011023700040e0701050c60403020110580570004030c1a0a11604030201050a27704037b0201101a70004030701052960004032f050a116
  | 7, 1, 0 => 0x4030201051a0a700040318050c0b600040307010c2e6040307012c230c704030701050c5b7170301050c1a0a704035719011005704030110052a4a704030110050c7e704030105230c0b70403520201100573117030110051a70403750110052470403190201050a7040307010c1a2e7030110050c1a387
  | 7, 1, 1 => 0x7d1703012f1005704035c10050c11704032c2f100511704030718050c0b7040307012c2a0c7000403011d0c0b60004031901101a604030701102b057040301052a0c0b70403020110054770004030110530560403570110230c700040310052411604030110050c2e704033e07010c1a77d17030110260c7
  | 7, 1, 2 => 0x4035219011005704030110051a4a7040307011d0c0b70403190701101a700170301100544600040318010c1a6040307011053057040302011005297040310050c2711700040318012f056000403012f102367d170301100c1a7003b030110050c620170301050c0a704031028050c11704032c100c1a117
  | 7, 1, 3 => 0x40307011d0c60403462f10051170403190110054770004031901050a6040301050c1a0b7040307015c050c7040307012c2f05700040301050a496000403190701476040307012f10237000403070105246000403015c0c5b63117030110056570004030718050c60403360110050c704030701050c357
  | 7, 1, 4 => 0x40301101d050c77d170301050c0a704030701050c27704032c050c0a11704032f1005451170403020110058073117030110390570403790201100573017030110050c704030701050c22704032f10052411704033d020110057040357017f050c70403070128050c7040307012c0c1a7000403011053236
  | 7, 1, 5 => 0x40357012c2a0c704030701230c357040e0110050c0b70403070110532370403190701050a704031901100529704032c052a0c11704033d0110052a704035701100c1a700040301230c0a60403100c1a5b117001703012f101a6040319012f101a7040357012f10057040319070105237
  | 8, 0, 0 => 0x17030110052a0c7000403011005230c700040375012f10057000403020110050a7000004030701230c60017030110050c0a7040357750110050c8000403012c102a0c70000040319070105600000403010c1a0a600000403012f050a60004030110050c5b700040301107f050c70004030701050c1a7040307012c10050c800000403012f101a6
  | 8, 0, 1 => 0x40319020110057000403570701050c70403070110050c0a80004030110050c27700040348020110057000403011028050c7000403012c100c1a7040307011005230c8000403015c10050c7000403012c2f1005700000403100c1a116000004032f1005116000403020110052a7000004030110052460004037501100c1a7040357012c10050c8
  | 8, 0, 2 => 0x403070110050c0b800040301100c1a5b7000403012c050c0a7000403012f1005457000403012f100524700000403050c0a1160004031801050c0a700040301462f10057000403730110050c70000040307010c1a60004030110050c0b70000040307012f056000403020110051a70004037501050c0a70017030110050c1a70403070110052a0c8
  | 8, 0, 3 => 0x4030110050c51700040301102a0c1a7000403015c100c1a7000403012f10052a700040319070110057000004031801050c6000004030110230c600040301100c1a0a7000403012f10050a7007d17030110050c70004032c10050c11700000403190110056040375012c10050c80403070110050c1a80403750110050c728000403012c052a0c7
  | 8, 0, 4 => 0x40357070110050c800040301050c0a2770004030128050c0a700040301052a0c0a7000004030201101a6000403012f10051a70004037301100c1a70000170301100c1a6000403570110050c70004030110050c37700001703012f1005600040319012f1005700040307012c050c700040301102b052a7000403070110230c704037501107f050c8
  | 8, 0, 5 => 0x403070105230c700040310052a0c11700040301050c1a0a7000004030201050a600040310050c0a1170403750110052a0c80000170301050c0a60004030701100c1a700003117030110056006d17030110050c700040307012f1005704036c0110052a0c80000030110050c38600000403012c2a0c60000040301102b0560403750110050c0a8
  | 8, 0, 6 => 0x4030701050c0b7000403180110050c70000040301050c0b600040302012c1005700040310050c1a1170004030110050c727001703012c10050c70004030701052a0c70004036c0110050c70403750110050c1a8000004030110054a60004030701050c0a7
  | 9, 0, 0 => 0x403012c10050c700040310050c1160403750110050c700040301050c0a600040301100c1a6000403012f100560403070110050c704030110050c1a70004030201100560017030110050c604030110052a0c704030110050c0a70004030701050c6
  | 10, 0, 0 => 0x4030110050c6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffff88fffc3003fc281dffc0fbcc00f0cf000f3c3fffffc00002800ff0000fff005002abfebaa23ff20c00ff0a000ff0023303feb21c3fc0b
  | 0, 1 => 0x33ff0f308ff0c33fc0003ffc014f3ff00f0f8800f002ab32b2a233320c0000000770003cc003c281dc3c0fb000000ffff05fdffc0003ffc014f3
  | 0, 2 => 0xffffff000ffa02003fc281dffc0fbcc00f0cf700f3cccffc3cde3fc3fccc00f0cf700f3cccfc014de3c03f4ff00f5fff00ffdfffc3d7e23c3f04
  | 0, 3 => 0xf0a0000f00233003c320003c00cc00f0cf700f3cc03fc295dffc5fbffffff0000fa020cffc3cc3ffc30ffffffff88fffc3003fc281dffc0fb
  | 0, 4 => 0x700003c33003c320003c0033ff0f308ff0c30000c081dc0c0f3cc00f0c8000f00000000001c00003cc00f0c8700f00ffffffc1dffe8fb
  | 0, 5 => 0xfffcfdf88fcfc30cffc3cc23fc30ceeccfce88ccf833ffc3d7fe3c3ff4eeccfce88ccf8333003c320003c000000000770003cf303feb3dc3fcfb
  | 0, 6 => 0x33ff0f37fff0ffc03fc281c3fc0f833ff0f37fff0ffc44cc0c5dccc1f3ff0000fff00500eeff2b6e23f330cffffffa88ffe833fffffcc3ffeb0f
  | 0, 7 => 0xbbffafb88ffcc33ffffffe3ffff0feefffee88fff832203eaa2003f008ffffff308f0ac13ffffffe23fff0cfff0f5a88f0e810000003ffc017f7
  | 0, 8 => 0xcc00f0c8000f003fff3f7fe3f3ffccc00f0c8000f0000000015dc005f3ff0000fff0053c3fffffcc23feb0cfffcfdf88fcfc3044cc0c5dccc1f3
  | 0, 9 => 0xffffff308ffac32effebee23ff30c0000000700003c3fffffc1dffe8fb1100011770007cd5401455dc00df3000f0a0000f0023bbfffbbe3ffefc
  | 0, 10 => 0xffffffff8fffff3fc0003ffc01707ff0005fff005c1ccffc3cdfffc3ffeeccfce88ccf833fffffffe3ffffc000f0a0070f002f3003c320003c00
  | 0, 11 => 0xfffcfde88fcf833fc0017ffc017f7ff00f0fff00f3cfffffffe3ffff0f33f005308f00c1003fffc003feb0fffffffe88fff833bbc3d3a23c3e04
  | 0, 12 => 0xfff0f5e88f0f813ffffffbe3ffefccc00f088000e003303fe80003e808cc00f0cf700f3cffc0007ffc0150333ff0f37fff0ffffc0003ffc014f0
  | 0, 13 => 0xf0a0700f03e3fffffffe3ffffcffffffcf0fff3e333ffeb203ffc0833ff0f308ff0c300000001dc000f3ff0000fff0053cfffc3d7fffc3ff7
  | 0, 14 => 0x30f000c1c0000001dc000f3ccfffacf0fff3e3bbf3f3a23f3e0c33ff0f30fff0c3ccc0014c3c0030733ff0f308ff0c3333ffeb203ffc08
  | 0, 15 => 0xccf0f0c80f0f000cc0014dfc003f7fffffff88fffc33ffc3d7203c3c00bbffafb8fffcc3fffffff203ffc08aaffaeaffffcbffffc3d7e3fc3f07
  | 1, 0 => 0x44000441c00103
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0ffc0f22fffd83d7ff4fd9bfc0c2cc55f0cf055ffc3fffffc11000082ffaa00fffaa0003ebffb3eefff25df0ffc0f22ff01030d6b3f03d6bf2f
  | 0, 1 => 0x3aaa2c39baa0077fea8ffffea809ff0ffc0f22fffd82ab32b2a673321d0f003f0dd00027c3c3cfc3fc3c0df000000f00f0fc83fea84fffea8082
  | 0, 2 => 0xfffffff66ff030bc3ff03c8bfc040cd55f3cf455ffc8f2a8c0f4aa8090c555d3c6455ff88f294c0fc2940d00f003f0dd00feffc3c303c03c3f20
  | 0, 3 => 0xf0f3f0ff0f037f2957b32e557f7dcf55ffcfd55ffffc3ff03c8bfcd60ffffff0ff0f037ccea83cc3ea800ffaffecfbbfffdf7ffffffffffc0df
  | 0, 4 => 0xc05300f00503433157c318157fe032aa0c30baa0034140c4c1980c0c2c055c0c2055fd800c003c0340000fc355cfc2d55fdbfffffffffffc0df
  | 0, 5 => 0xfafcecf99fcfcf4c2a800c0aa8000eeddfcef9ddfff7f3d7c3fc3d7ff0eadcece99dcfcf701430300143f2005001304400020b3d7fff3fd7ffff
  | 0, 6 => 0x3faf3f3ffaf037ff3ffc3fcbfc0d03faa3f3dfaa027c54884c51888082ffaa0ffffaa003eebb2b2e67b321dfffffffffffcb7fffffffdbffc0cf
  | 0, 7 => 0xbaeeacb9beec877cfff3fcbffff6ffaffecfbbfffdf7297fb32ed7f25dffffff344a0020bfffffffffffffff0f0c0f00f0c80000000026403f3d
  | 0, 8 => 0xc855e0cb055fdc3fbf7f3fe7f7ffdc854e0c9054fcc000000000000d20ffaf30fffaf0343fffffcd1aa8082fafdecfb9fdfdf4548c4c5988c0c2
  | 0, 9 => 0xfffffff66ff030bebffb3eefff25d0c00300d0000243ffffffd9bfc0c205001304400020814004c11000da20a0f2c0bb0f0177fbfff3fefffffd
  | 0, 10 => 0xfcfff0ff2ffffc3fea803ffea800dffaa0ffffaa003ccea83ce7ea801feaddeceb9ddfdf7fbfff3fefffffd030a0f00f0a003f3157c33c157ff0
  | 0, 11 => 0xfafcecf99fcfcf7fea8ffffea809ffffffffffffffffcfeb3fc3febf2f30a000300a0000001433c00143f2ffffffffffffffffc3c303c03c3f20
  | 0, 12 => 0xf0f0c0f00f0fc83ffffffffffffffcc55f0cf055cb433d7fff1997c0c2cc55f0cf955fff7fea80fffea800237aa1f34faa023ffea8c3ffea8090
  | 0, 13 => 0xc0f300f20f0343fffffffdbffff2ffffffff6ffffcbc3ff03c8bfff6033aa0f306aa000800000000000000ffaa00fffaa0077c3c303c03c3f20
  | 0, 14 => 0x90000340000002640001dfcfff0ff2ffffc3ebf3b3e67f3f3df3ffcff2fff013c0c003c0340000ff0ffc0f22ff0103e3ff83ecbfff70
  | 0, 15 => 0xf0f0c0f00f0fc803c00fc3740009ffffffff66ffff8bc3c303c03c3f20fbffeffbfffc97fffffffd9bfffe2fffffffffffcb7fcfc33fc37c3f2f
  | 1, 0 => 0x4000c01000002
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 58 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 58 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 129 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 129 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 129 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 129 then wireAt i else 0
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
  | 5 => 38
  | 6 => 1064
  | 7 => 2267
  | 8 => 586
  | 9 => 36
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfd8bc300f3a79acef044d21ee1656550d9dd874fd39db402c8373744b91f4466b744d1e1b243a016b1b8cfd1a314970c9cf8e6b69c05de61930a07f69301ac8391262c6288fd62f87f5ec04576cdb63a765a8e6768f7f96e65e0a5d061d47f7d57b15c87534e83744cb9adc848dd2fc83eefccb239f4e1b6361fffa02ac4590f16a2eda5165b4f9415576c270ee204da0d07de3e0ca3b5de
  | 6, 0 => 0xddf49570dc800860dc001ce0d69d0760d53dde30d1c37d30ca175970c510c860b4767b40b0bc05c0aa150f409b111eb097b9f41097270de0971d09908f61775085c73e40828765607e0118d07da9a2207d1f27c07b1793c07a50eca0799421b0776f3ba0744030406ded17406b2a74706a3406d06405c6c062f98d3058c116105590a020555e39a051bc774049ee14d04863c1c04649dd90413618403fe10b503ab4207039c42fa03804f07035c9e2102e58f2b02cbff9802b7e64f026096ac024c628a022dc36b01a33d3b016107d5015c9f6f01446fd2013cee5a013bbc0000f6939e00e0c68e0075269b00437a850042f384003a36ad00105c45000e8ef6
  | 6, 1 => 0x20764c8c206b628a1ffbff2f1f1e75001ee6f0fb1ea9d79d1e761ca51e2557f41e03bd8b1da28dfd1d7e9edc1d0cbce31d060fef1c91b02f1c5c6f8e1c57885d1befa6c01bc7350f1bb968751b1ee1621aadd0301a23a2641a12755b19fe602a19e4be8519de54f7197df74d1909367c190591de18fe57cb1878813d1817c964178040b8174ea151167298111621d360150082e514df982714b9412614ae1eec1490e7b6148bc27614648b7313bcc61c13389f4513363507130ce20713015cf312b644881239ee3911e4d54611b62a96117688481169c8921105b1e8109d73f9103072331023ef000f3e72800f1022a20f06c4770efe0b3a0e162c930e11f88e
  | 6, 2 => 0x2d2392b82d2123c82ce520b52ce2c8fc2c6ef2492c32b39c2c1df6602c151cff2c06f4e62b739dc82ad82ba32a520f802a448f782a37cf132a0d875729c15f90294f9931294f4f6928edd3e828660393283bf9b0281d266a27ee85d0275b920526d07e2026af0876266322732618eeb525f5538f25d6abfc25d01b6d25a1fcf1258f5dbe257a5bd6256e3c8d256df40d25127636248f97442404c9f223f8746623e69e2923d9709623a15fd62393f2022359026622d904f722b9c5de22b4d44a22754e2c226cd09f225a32372249bb972223d98b21f40ce021c2e59021bc88db21a84b1b2160afee20e5303220ddbb1c20d9556b20c7d2e6209b01f220898638
  | 6, 3 => 0x3af777873ad28c7b3ab35d913a88f9023a1d59af39f6c18439b2d81e38b266953891017d380d99f137e34c55379198f637453f1236552744361abe4535f7f2bd35ef20c4358a4589357c0a97356932d2353cbb8934e8a54934b9efcf346f5728342f12e234217af433d88edc33bdd48c33a83f663368c61f33577ab533062eb732fc7e7c32dc6e013275bbf731f54e0131d2f23331b528b631acfaf93196946f317c740b3174944731553d083109968730f8d5e330c25e8630b6381b30aee20130ab7eab3070b0a9302912c93026e69c2fe323cc2fdfbd612fb362072fa37ef32ea3382d2e8edd422e6739dd2e5bbf022e233e032df8d8232dd5e6cb2d27a760
  | 6, 4 => 0x4dd066a24dcb183e4dad1ffe4da74c9c4d697ca24d51a8794cde6d654c9430884c8bcef24c55d5bc4b2378404a0aadc049539db548e58c7a4802432547f58a7947824e564754107f46e0997c466a833646341cd2461b47ff45a99b6a458f07bc4543cd79451ff299451a74f5450dd7ff43f8899343e377bc43cfd02243a9696542800f534275c65e424eebdd423a78554126f96340fa384240911a6f407a08de3ffc92f83fb83f793fa585df3f29ff6d3ee833283ead3a703e9703aa3e58abd83e46979b3dcea8cb3d8a3df43d5a0e033d50e53b3d16a7303ccc59643c9c7be43c5b5a663c57f9a43c3297763bf93f8c3bdff3283bd5fbc93bb808923b673257
  | 6, 5 => 0x5bbb53775b5b8b7b5b18a40e5ad5be145aa29fd45a946ea85a69591d5a4f42775a3fb8f559e1f99b59a801f0595f036e594f5d19590c21845905c9a05874e646586fd862582a4d65581fdc6457f1303457d4ba1457cd07f457ba7e9a579ea29a578a13445779aa975744f61456dbd84156ae484d569f17fb5643a3e95638a69455c77a4a559997ce55508efe5514371e5506fb85542deaa353f3877c53c86972537ed5f95338856853051b0852e739b652ddd9535290ea14523c3461523163a55217a25052157e7451ef5c8851a816695164ba37511def9c50a594f45088ef995005e8cb4ffeec8c4f4171804ebd24b34e8a71224e5c46d24de987784de48956
  | 6, 6 => 0x6b7b2a916b38251d6b2fb7886b13c9c36ab6328f6a53a82a69ecc5ed699b3a5269904ec96941e4bb68e35cb668a8702268675671679e1312673d081467377d8e673453ce66b482ed66b1d0ff66292e446621008765caa14465c62ebe653d8f586533c6e465333af364e63c0e64d7e24f64ba850f64a316d164883e93643cbcf464296c726417848163f0fc6563f097a363deeb0d63c1914c63b96b5b631ceb3862df42bf62d68cc462c2661b62bab9e5626cddb16264360b61dd1f6e61adac266144ead6612d715260c081b75f9bb6895ef048e25ebd9f495ebaae945eb0fe595da6d00b5d48a1385ce01f895cb7917b5c95a1805bf34b645bdf984a5bdb6679
  | 6, 7 => 0x7e33a3657d6b48867d65f0d37c50404a7c0d88287b5627b07b549f0a7a2fa2927998894b795985f179330ded78b79b83789bc56b78590d817850e97977f8cd5877e72bb377bcecee77af39df77935169777e403977306a8a76c2f16b75fcd31975f67b3575baeae375a42cb4750d01a374e917c374e1e1c974709886743131607425d71773c5482a73277a4e731a8d9a72aa0cf3728a49637259fadf71f7ad1a71f04a81719a5c9a70c1c2d870b416ef706f878e704d64e5702cb76d7022931e6ff53bec6fc691696f2ce5f66f0c327a6eaa88206e8cc8f56e8159276dc9b3526db7664f6d7448576d0a7e766d085cdc6d05070b6ca0773c6c680c4e6bd88fe0
  | 6, 8 => 0x8b54cbdf8b4125908b02f4388abb56588a46eaab8920b89889040b4988ecfda088d09d1088bd8ddf8828d6b2873d46b387226d4286d2b80486a7608e869460328640ed538605e1578603414d85fae40285a5e440849fcae6846e4bd084689b4d83d4448683b745da83a0898e838033e783801777834fc4dd833bb76a82fbd61382fa0a2982f9832882d82eaf82d04c60827376108273474e826f01c082332726820158f181d371aa81a87d6b8169c1c08108361680e1adfa80c9db4a8085d46b8064268480625efc804753638012bb948000379c7fd15c9a7fbd2a567f9dde307f7287787f3dbb337f17c0627f16dd7e7eda83637ecca02b7ebdb9f37e8ab7f5
  | 6, 9 => 0x9a13123299ab9638994be7dd98f0903698f04cfc98dabb9398c1f98a983596da98309ba0980c912797e194149790f0c69736ac5c972ebf7396c4db05967355c095e8d45895d582e29533670294fdc13e94d7dd4894cd797394ad9e83949feb74949f1482949a5b339478f0b5943774549391693f9344aa249323450c92f9ae4292ed692492a64d9192556069924b4ad092247bbe91f0218d919f5cdc915d208591567ee791475f1b90f6216390ba2af9904c34c7901d2d8f8fceff188fc705768f56d76b8f56506a8f114dff8f019ab78ec156718e8bee0d8e6ff0ac8d8b67128d830c3a8d07ff868c833b648c7501948c66c0b18c33efc08c28d7fe8c06d7d6
  | 6, 10 => 0xa8c4b20ca89d939da88571b8a83f638da82b5118a8278e2ca7d83ee8a7ad40cfa77f9e27a71e1281a6fd539ca6b22c43a6a97871a6a356c0a624a52ba5c1ad00a576e40ba50bfcbca4c79185a4ad69b8a4943aaaa38318c1a3474164a2e4ea67a2d02302a2cdbd5fa2babde2a28b9514a2011560a1e6540ea1aedb76a17465b1a172dd0ba16f6ac0a15d045fa156e2aea0b5fdf9a09a0f09a094a980a03bdef9a02afe41a02a6ff99facb8849f6427a59f62151a9f3a30f09ef1341c9ee0f7229e8acd229e4d92679ddcd37e9dbfbcdf9d9934c39d735f779d54d8199d47bfcc9cee717f9c76aaf49ae229079abb33039a6d4a6e9a4a83089a3066e79a280052
  | 6, 11 => 0xb808fcaab7d2da9cb7c8b87bb6f508e8b6e43125b6d78503b683f91eb6736e59b6401ee2b5e141cbb586e2cdb57273e1b4e2e45eb4a112c3b4743d2ab46c53b1b42fd091b4125283b3fc1b0bb3c9ea60b382c8d7b352f7ecb30fc1abb3021bf1b2d78ce7b299b370b289f444b2896d43b24cc229b20f3208b1e2f2b3b1da851eb1d2b0c0b12def51b10769c6b0f45280b0818db6b03985b4afac9c5eaef03747aea98fa1ae8054acae47307cae46b11dade7a703adcac8f7ad797d45ad71b1c2ad12cb3bad0f8150aca4697bac2c6b7dabf24c4cabcc18d7abb46711ab4337a2ab330c29a9facdcba9699715a90de4a5a8fa3d0ba8f3f093a8cf8cd3a8ca5a92
  | 6, 12 => 0xc7da35d2c7974a9ac6e45bf6c6b06b64c65cf121c5f742a9c5eaeea0c5e408fdc569bba0c50d622ac50b4fa3c4a175c9c47f097cc37d8d2ec375a045c33af6b5c31b0bacc2abd50ec25f196dc1ff6ca0c1b1a64ec18554f6c170d21ac157dcd5c12724e6c125f104c0a7f54ec0a2a7aec08c9dd3c077c33ec060a091c043cfa4bfd63d2ebfc425b8bfbedb91bf93ae51bf6a25debf1a8222bef680b2be9b3a3abe76f2edbe734e4fbe28d713bd8a6761bd68d053bc6f62fdbc567a29bbd1a8b7bba594cdbb8acbeabb390764bb1b661cbac404b7ba6e3f56ba0c5ee2b9f6773ab9d247e4b9921621b9675c89b95c2cf6b93c6653b8e93dc9b82400f9b823cf42
  | 6, 13 => 0xd6301af7d5ec2fc1d5e6e299d5e25cf3d5d9ef5ed5a81f92d55e8c19d5113b64d4db560bd409dacad403029ad3fc99b3d3fc12b2d3c97b73d3a915aed3669494d32e08fad2fed2b0d2f4203bd2e32d08d289939ed282f3f1d2779462d26c6f5ad26659abd20508c8d1b5ff6dd198d191d169122dd168ffc5d12b63e8d0f0515cd08a6148d0562e41d045e814d03a4fa0d022f3becf4d4ea7cf3d73becdddc2d6cdb9bdddcd40495ccc828e10cbdf299ecbdeefd6cb8111c2cb631000cb5aab05cb44686dcb3762b2cb1694f7cadfa874ca6edb80ca498870ca34054fc9fd53b5c967d71fc90957f6c8fc963dc8f95616c8c6bed7c8bcca6cc8ab79e2c8068be6
  | 6, 14 => 0xe5afe7d6e59b1a55e56a4f69e4c6eaf7e4b60562e3eb65c0e39955eee3875a79e34fd16ee34ae608e3498518e33be9bae31ddd61e2f7fa65e2c99f01e2c7ca74e286ffb4e263b4ace1ff34ede0f5509ee0e9b1ece0b33483e08d2791e06651dae05f52d3e03fbe16df9c86a3df97777edf79dde8df6e211fdf1ad05cdf0d6462df008f5fdee72b7dde648a05dde2086cdddd9ca3ddd2d6dedd7b5662dd580b4fdd01454fdcd93815dcb4d74ddcb2fb83dc6f9ddbdc5ad773dc3acc6ddb38ed15dae557ccdace999dda7b18f6da63a029da2e87d5d9ff9284d9f2cea6d84a2a72d7b4b64cd76729c5d758eff5d71ab76ad7129081d67228bad65a599cd64b43b1
  | 6, 15 => 0xf6135165f5ad2c0ef524d58ef4c2aa76f4af2df1f45cdd01f439b9e0f3543d19f338d4aff2f9bf67f2e753ddf2d73913f25fa65bf24f3daef1c3922df15a71c5f1419069f10e39abf07b17e7f006fa02efba9ba1efb22e0cef656b08ef2f4ae1ef1068efef0d77c7ee464d72ee18ffe2edb36c6aedb1e797ed663ec5ed1dade6ecaa0821ec7da980ec60509fec447d88ec31a06bebb555c8eb84bb81eafcc42dea988daee9e91afae9db62a8e9d812b5e9600439e934efcbe92f85eae91725d6e90ab517e8afba31e898b755e8662453e81daaa1e803160be7acc64ce796ad9ce7862894e775e54ae75e9919e75d940fe6fdde93e6c5842fe6953930e6044e4b
  | 6, 16 => 0xffeba25effd7158effad7566ffac73ecff98d0fdff526d3bfe8a125cfe084a3afe06b214fd6d5ba4fd4c7e15fd3ac465fd3658b9fd1dd8a3fcb69f21fcb2b285fbef47eefbd25725fbb1605afb26ed0ffa6827a4fa5defbcfa2ae233f9c5dbf9f971ba51f961e13df904c2b5f8f30f0af8dfd5f6f8bbd628f87d7e56f86f170df86a8a06f7f6bf6ff7b5b2a0f7a9f0d2f775b7b9f72d733af67e384df61c3072
  | 7, 0 => 0x828fed708165c6807f6307207e50f9707e0118d07b893450798ef0d0777a26e07656877074d7544070b6e2706ec7fae06e2e06806d066ef06ca9c6906a08edc0694c2350690dfb0068ecdb5065df0bb063e63f9063a013b06378bd005f4be1205dba0bf05d32b1005cff7de05ca5a1905c54fb805b2eac505a7c763055fa3c60532d2370532601b05241a2504ded43204dbe27c0482ae20046ebbb003a5aea7039a82b7037a645a0331cac603255ed0031f2632031870e002dd52e502b6fcb502aaeda3028e484802889b7e0284b540025d3a5701c41ae101a7e091018e690b0129179e0124290701189fc600d3768400c4ead7007de6070016114400132fb4
  | 7, 1 => 0xe0b84730dbb79ef0db9b9510db34ce60daeef0b0d9a67fd0d98f2ff0d5e0bf70d4e95820d2f75e70d1c37d30ce919930c95bc360c9069710c8632b40c7e4ac30c79b8d20c6eb1cc0c69d40f0c3025590c2ff16d0c26e5a30bff65300bd8f1a00bd010d60bbf37fa0b7013800b6bba220b61c6690b529b430b4d58720b4c435f0b4132240b236e970b22fb1a0b19a1d30ad79ab60accc1990acbc8520ab3f5760a9fa8ca0a924fb20a80aa8c0a75aa570a62d6230a37a9f30a36dea50a3643350a0eeb570a00f85909b4023509a8b2e309a5fecf099e74ce0991e7a509917c470972b05e0971ca1b09646595095a8d7908d775d308aa557f086b05f40867d6f5
  | 7, 2 => 0x163374cb161b607615f03c1c15c20c2115b2a53715ae5cd715653d68151165fe1507038514e1e91414611ae1145613db145317e414061e1d14028fce13fda563139ec34f138acee913181fe3130aff7612ffc0f812ed65f812e74fd412e220cf12dc3d3312dc1a0212d7fb4712cf697112be30d9128fa5881289117b1288b046126a92841235f00a1218d9d311e2304811cd590511a747891159fa1d1158bc8d11387630112082bb1117f30010f7781810d12bc4109959ad10873aff103915951008ac790fd56a830fd1d4910fcf05c80fc530440faf4a350f856abc0f5a2ecb0f4df9e70f4449ac0f3e2b760efe0b3a0ede5bb70ed4fd100ebf24700e499dbe
  | 7, 3 => 0x1b8c8acb1b65799f1b5aa7ce1b57ba8c1b57338b1b4e194a1b453fe31b3998de1b29d6751b249c4c1b1847081b0c122d1ad9f8181acbd2a21ac7ece01ac1b56d1aa2b16e1aa077081a9c1ed41a70570a1a2e5d261a2448241a1673fb19e4b47719bede94194f03e0194a9f6819324a891929eff6191f0471190d0e0418fafcac18df249518cd0d01189eabce189a75c218917f94188c8d0c1841966d1836c62e1828b145182077a417c2485d17bb9a5717aaac961788ef501779933a1751b792173ef4c4173ca74e173acac317355bf6172babbb171e5c0e1702826616f8c3a616f1fadc16e3f63b16c4ecbb16a2410f166065a6165dfe40165cb2a916377624
  | 7, 4 => 0x2250555b222383cc222118aa220099e721f7c20021cf85c7219bf6d0218a64562185dc37217bcd7d2158bdcb212bd5322125b1672118d8ca20c7d2e620ba00dc20aa94092096603c20814bc4202df90d2009c021200922751ff874121fcf63731f8835791f62f7711f4677561f25c4b81efc58d31ecad99b1ecabe321e8931f11e4340ea1e0058df1dff6e551df5c4f81ddddd6f1ddd26ef1dd9276e1dc428191dc0ed751daf8ff81dabb3e41da432d71d9d28b51d9a85901d5b21981d1ff9bc1d05ad701d03e1491c9476741c9308ff1c8311b51c6686f61c39fa3c1c198c1f1c1503291c1284641c02e4e51bf4b44a1be8573c1bba68721bb5a1481ba9074c
  | 7, 5 => 0x2b2189222b13444e2ae5ec362aa9255c2a9ff2af2a7dc5052a6bb0532a2da5722a20277c2a1e2e762a14a1692a0366ad29f5b39e29da1e682980c29c2955d3972920d6ee291ab76a290b947c28e13c0c28c3a7c328ba8bb028b6c72128afe98f2896df982892c9352880dc4028708577286f8452284b40b32831e3b92817f98f2812272627715c21276d8cbc2749cc4727489696273f09892729304f26c65b7f26b7a5be26216ff3260ff323260ba42c25ddf76025c4720925b7586925b590fb256df40d256a987925651281254261af24f054f024103ef623f07cd123e1e1312399309c231e048e2304dae022e56fa722e1c08922b7fe0e22a39c5a227a492c
  | 7, 6 => 0x33f67b8d33bdd48c33b2c29e33a89579338b1457337c49f8332b6cf0331be22a32c927a132c69f3432aaa043329ee460329a94e132814999327951d13260b7ac322c2f1a321a0be2320f04dc31e54e8131b7afd631890730317940ed315acc6d314db228312ec516310838fd3070b0a930566f673032c0d82ff3d82e2ff39f242ff107542fe8a6a72fe26bf62fc6f0e42f9284142f7e29e22f6aa2882f472c512f4474022f355fec2ed106232ecb96122eb8b4e82e4aff5f2e146e732dd8ec832dc1e02d2d9cf30a2d5e9b382d15dbf32d0b08af2ceec5e32ceea4f02cc994be2cbfb75d2cba5f7d2cafca952c75a4612c7290422bdf030a2bd487d02b32a9b9
  | 7, 7 => 0x3a7a6f103a6d9d903a63d8b13a6372fa3a1a85c33a12271c3a046aa13a009a2339e3091d39ae175339a4e611397efc373971f2c339636ee8394cd0b7391ab80639172b0f3909eeaf38d3faad38bf35b33899b8e1388767123865c14c382d8f7738019ffe37fa389c37f723b837f1618c37efd32337ec5dff37e2065137dbfef837cf64fc37b29af4378255a2374100aa372ed2c1372b024336d57b4236c497c636a7407f3661bf253622fc1e3620a03035fdbf9935e99dd335d968a535d7ab6f3590296c358231293580382335747c403570fd18350e8d4334ee4cf734d143a234b7dd4434aeaf24346b68ca34647388345871ff341c5d50340528fa33f8bf98
  | 7, 8 => 0x42a809fe429bb670426118cd4222f01b41f8e2d841c6991941c5f7d741c3487d415846d04157c7be4148147640c36ce540827c9440811af0406ff4764053abe34045670f4026b63d3faaa6243fa6b69d3fa021c53f9f67173f5b35893f592e863efbbcfe3ede5bbe3e9204e53e1439d73e0ba9c53e098a5f3d9b459e3d71fd593d6e723e3d5b51753d4d45463d0d3c6a3d084ce73ccec9b43cc98e253cc314d03cc0bad23c83af333c5fea2a3c4dd98a3c3e78113c3bbadc3c1ed1c23bed95723bec9c393bbb8b303bb88a8e3b8dc5133b7cf6613b6671ed3b3ea1f73b0ed6ec3af694ca3adbcc2e3accac353ac9ad803aa265f23aa0418d3a99cd023a89386b
  | 7, 9 => 0x4b3709f54b36c4a04b2460544b2135524b1336884af763d34a0a94454a07ce4749f621b149e315b6497e8ab7496209e8495a2b5d4959aafb4922247a48d891014869a69c485d290d485a8312483be767482d98704821a6fa47ef23c547debef247d9b37e47a798f04799d6f147323667472f49f7470f27ab470ee00b470552fe46f506fc46f3f1d64691e89a4684937d464f4da14646852c46340a0b4627e0b845d63c9845c56734459d1a4f459a7aba4587912d45806f5a4561370c4508ab2444f32aaf44efaef644e317154488eff6446a564443ff470e43e863f143ce55d043c4a434439cf8a643662798434d7d064346ea6b4328f2a3430cfd4542fc4e1d
  | 7, 10 => 0x50b0fb6050a37433509ebc8c50707b195067a0565047ce895028c203502599394fcc83ec4fb9d9364fb750c94f83972f4f7da1224f71a3874f680a604f47ef4c4f35bafb4ee29ddf4edf7aca4ed214934ec129fe4ebd24b34eba17464eb804f24e9faf814e93dc6e4e832a774e67f97c4e3ea2d24e3c11704e10be834df6cd324df64e9c4dcc1b5f4da171e74d9f9e9d4d79976c4d532a234d51a8794d4c34e14d28a2c64d21c7fb4d098e084cf970a54ce7323a4ca4bd904c9ad3b34c7de44c4c74d9df4c5b541d4c4ad1124c2a04e94c1fd2234c077a304bed02054be15cf54bd7103a4bd55a304bbfbeb24b92619c4b7d67564b690af24b55e40b4b43dff1
  | 7, 11 => 0x58a7d399589a9cc4588647da5874373a57fc2d4157e37e5757e0996b57bd5dca570e73e25702d8b1570229de56f51c3656e9dbc556d9ccd65694a3c5566fadcc566bc78e561a4d3f55fd98a955fd903455f8209255e8aa5f55e1205e55afe7485584c67555676c7a5562b203555672e154c0169154ba88d254b47e7254666e71545907f8544853f65438dc025431b23f54214e0b53f210b553b46d8e53623069534612f953452d0253272c7c5313127f52af2e955277ab615270f6e45270e9b8520b52db5202795f51d54e5151a88ed9519d67b3516fa747513f899f51321114512c6a72512ad875512770e15121ce42510c32c450fe289c50dee51150d50cd4
  | 7, 12 => 0x5ff7ae685fecffb25fe36ae45fd3f5195fc7fb7a5fc4a3aa5fad5a475fa64a485f9bde0f5f83829a5f2844725f13a1b05f037e3e5e89062b5e7bfcba5e7af2565e6d15f35e28e5775e1292965e0d6a655e08d8745db7a25f5db6caca5d5851685d4940445d317bad5d186c365d16f8cf5ce708675cda09215cbf2cd95ca778a05c8704475c7c04cf5c5ae7f45c4de8f15c3a24205c34cdb05bc683435b8d2b325b7034a45b60eb4b5b540e885b40b6ca5b351e715b2d94705b17777c5b04eb6c5afc5b5a5af10a935aacd4df5a8653cb5a757c2359b16c6759a57c0a59a0b787597460c85954abc05946b614594545ac58d3281458d3150158c5e68058bc6462
  | 7, 13 => 0x684bfce067e20fe067d461c167d1992867cd5c8c67c1e97567adb0e367ac52be679e3ab867700b0d676ae4a96763546f6752dea3673d759c67283fb6670bc797670425a966f87fdc66e6d34666e46e66669c50ed666254656658320f664adcf26616fde36610641f65fdfdb165f03a8365e2378665df9c0165d9ab4365c94296657bce9e64c8a2d864984a8564933be8646ed7736467ddbc63e20f546394632263737af2632afeaa62ddcc1362d07d3662a89ff762a636be628e9098626faee7623f17f661d9161e61d77bfb61d112ae617ec33d6136b10660a3c671609ba7106095c374608f820d608d2adc607fa3f660656e9f6051f21a603e2e9b6000eb74
  | 7, 14 => 0x6edfe1eb6eb6de856e8c9f706e7696f56e74d7686e464c076e1b776b6e156f746e0026636da404a86d9115026d8dd8eb6d4f0de56d3fe0e16d3652536d36162e6d2eb8f96d1c7db26d1b550a6d0a7e766cdf4af96cc833996cb685606ca5bfe46c6b07056c4760526c42b8326c18c1a36c0fc3936c08ef766bee0e686b58ac7e6b21f2666b03a8106afde7bc6aefe1a56ae8dddb6ad97ffd6ac987926ac0491a6a8773836a75a6d96a3a5f1d6a38ec4f6a0f323a69f45ddb69e5e9f569d8a4a169d06f0569cae70769be0a3c69bc6b2669b9a14269acb95069956f2569904ec969658b746954d60169221de768df2e2e689eda7668930505685c37af685576ae
  | 7, 15 => 0x74f24ecd74ad2430748985367480d247747a60d27440f1177412553a73ff257773e5a4f873d709c873b74bd973b1119373716824736c6ac3735d3d7c732cb95173273495730fdeb072d95bf472cebea172b5aca072ab5f4f728af817728a496372800926727f3775727d876d7275780a726581d47216aeb7720a9f777206812871d3a02871b6c75e71b09f9d71ab3a6771a01830718fe31d7162bd457152b6dd712bff337115b6e97108289170f7a15070ef5f0470be612170827fab707b7fa4703978877036c48e70325540702759d9700bae0e6fe4ee326fe4a1f76fd9346f6fd0e1206fa3a98d6f43ea976f07c7836efe08486efc04706ee55b736ee13b6a
  | 7, 16 => 0x7c0617227beb015a7ba9e04a7b871f927b5a16757b3ccdc57b3759e07b2108ee7b19970c7b0e41a27afe1bfa7afac6a87ae7aace7ab74e3a7aaff6907a88c2e67a831aff7a1a79087a0bcd8c7a06cb5c79c53e60796641d97955f1c4794b998979227995790cff8978de9bf3789f72777891b1e4788c2ff57860e639785978f07851b1f1784b710e78390eef7825d0067820b760780bf53677fab97477f9fe1677e5f75777dc5b2677cbd182776434b2773a9c7c7731337c771b7e3f76e3667f769bd9d3768d3e1e768329767668f330763767a97629f68875c406ed75c3d9a975c3c69675bc1a0475b6981575a1d11b7563c6287563827e755e1631753a741a
  | 7, 17 => 0x814fd14e8145ad868130b34b81280318810a9d7c8106891180d1c6c180cf21668095723c808514b780746573806c43f7805cb6af804b15c88032d8128000379c7fec22567fe6321c7fce8be67fcc2fbf7f89bf0c7f6c93bd7f6227847f18940b7eff65357eee8de77edca55a7ed9c6647ec9c7b37eb89a327e9037aa7e8ab7f57e7424c07e5cb7727e2569957e01afe47e00c8b67dc78b817dbbec7d7db5374c7d8ce61a7d87996f7d80ec7b7d6b8e997d5d0eb67d4c0a557d4ae48d7d4a419d7d0c8cbb7cf9986b7cf4097c7cec75c67cb35c397cb0a8c47ca19dfe7c9f7e7c7c96fbdd7c8a058f7c86e6b67c4ca9997c42fc2b7c18f6077c17ebad7c1294e0
  | 7, 18 => 0x8833f551882f47c98826a03487ec3b4887bd1ad887bb51d987a505d88789a352875e584e875886638757b52387299de487156b288708d3be86cd349d86bb989c86b039ef866c953e865fd91e864cf5ee86485c5285dcb6e885a98f2185a616a2858d52c28568cd8f855461b284987a32848eec4d845b963e8457684884430e13842e2731841b45668413062b83ff89a683fc792c83f79cbd83f5468483e5a91583b99a7683a92b84839e5a0f839142598379d2b58371dda783324e8f832a83598320ada882fd761082e67aea82b2a8608297589f828ac9e38280c95f826c80338268751481ffd04b81db8c7a81c8d79981c8c2f4819c32b2818cb966816d7633
  | 7, 19 => 0x8f839b2c8f6cde578f533e868f1ba4238ecef1528ec451bd8eb6e2ca8eb3ee738e62c1308e47364c8e3bba558e3ad9088e0d0afe8de937868ddbb8e98da3b6898da11cc88d9ebf6c8d9225708d8bf85f8d6b31b08d28b2708cfc5fa38cb5433f8c98d2ec8c916c1b8c76a0dc8c764e5c8c7501948c5fd6378c491a168c1589408c030e3a8bfcbd328be212a78be14aea8bd60d088bd4c2288b8fb9c58b72b9708b67488a8b66f8ce8b33bd8c8b1c22458b02f4388afb01a48aeedef28ac431318ac1d3288abc8d908aa2abe88a8e52cd8a7a9db88a26841389f0af2c89a6227a8995992e895dfe5689072db888cc1d9488b8a27988b6d63c887bae82885bec33
  | 7, 20 => 0x96f40f9396d0bba0967b6850965c9589961ab301961793239605221595dce18f95c31af895ae041a959ee85895986a1d95826379956457209522500394ec4b0594cd797394ad781794acc95294a11c32949c578094872291947cfc899474f1029437e563940baf2d9408ca4793d89eaf939c8143938b73e29386fda99350940a93183aab93119f5092f9ae4292eeee7292c9507892b6ac45929280409274a528926e1ede92568347924e03329242763792332bdb9223dc8591f2bc1391e1923691d7e03791cb463b91c65d4c91bf24bb915f1cdf91333267912ace6d91248d7d911fadd990b5dc029061903f904bf60b903b53049039535c8fdac9c18fd39d57
  | 7, 21 => 0x9e5912e49e56811f9e4ff7719e4524ef9e3ec9409e2ffdbd9da9a9399d8d66309d491c369d2190a19d1758709ce2885c9cbf3d7b9c8b9ad49c869c639c638aca9c5935c29c44bee19c368c259c0945a09bab3d6d9b9db1279b80e93f9b5baa0a9b4d69079b03d58e9afd8f8d9ac04df89ab0844d9aac9e129a7d97af9a79e24f9a67f3379a4707359a38fa2c9a1f4f479a03f03099dd275b99c9a77399c5d288998ee07199709f4d994e82a6993e76f19939dcf699341ed8991ff61b9903467598f04ae198d07cd098c58d0f98bf09c9989a6e7d9811ba8397fef33797abb68297925b579790dd1497906b5897689768974a88e297348f549725a7af96f77cf1
  | 7, 22 => 0xa6375980a5fb4e81a5e766a1a5d62380a5ae4bd4a59d0498a508e090a50155e6a4f1500ba47fefc1a4755945a4626ff5a458f3c0a4484375a42ac53aa3bde632a3b71eeaa3a0eb84a3625f11a3351181a308fc2ca2e78caba2e072faa2abd7d4a2a47072a29a0af9a28636cea26e04b3a2319c62a214873fa1d0684ca1b7e1a5a1aa57e1a19a548ba1552d5aa13530fba11bb6aaa11a685fa11000c9a10e618da10bf6fba10849b1a0e5f819a0ba2447a0b66bd4a0a58af5a099dd19a08cc731a081f3eea05049a0a0230024a01eb4169ff7191e9facb8849fa4dbf99f856e3e9f5bcf209f55c7409f0e8e4d9f0c24059edb54839ecb85e19e7b41be9e672afb
  | 7, 23 => 0xaebbf7d0aeb1faadaea402e0ae7bead3ae762809ae506df5ae49084eaddd0893adb0dd5dada685f3ad975e97ad8c8e58ad6ee3eaad1aed5fad09eef0ad06ab7eace55edfacd324e8acbd047faca4697bac7c9dc6ac6ebf02ac3858daabdbb680abc454a3aba54841ab7128a0ab20a736aad0ee13aaadf602aa82d705aa4ad4a5aa4544bbaa3d392eaa076f32aa03e716a9f06a91a9ce7a41a9cb87b4a9729df9a8efc426a8d0e661a89b90c0a888922ba8806b5aa87be044a84b0f56a803657ca7ca4bdba78bb434a76b4f4da72e8ba0a6c90998a6b2e7f0a6ae84b7a6a9957ca699bdbfa697cd48a691e578a680339fa6768364a6762452a66953c9a6690be6
  | 7, 24 => 0xb4f3272db4abb72fb4743d2ab46027e4b45948fdb42a6de6b42540e9b4165944b403b48eb3fdfd49b3eefb9ab3d1d119b3d08424b3c24a54b3842a74b37940e4b35e9826b3562109b34fb490b34d471eb313de72b2f9fb01b2ea0eb9b2e61f3db2de1dc1b2cbded0b28f99edb28e70d0b28bb2aab289f444b2896d43b2822919b2701879b26a3914b256d604b1f47cb3b1f3ef25b1efeac2b1ea3e9eb1dc21bab1b90588b19e29acb194a214b1918fb0b177d426b16c1065b1598d50b148adb3b108834bb0fe0b1db0faec44b0a9ff62b0912b08b07a1cb0b056e0f0b041fa42afb77c2baf8a98efaf4456e2af3327ccaf1c30bfaf14a6beaee36da8aed822e5
  | 7, 25 => 0xbb6bf353bb5f66ffbb49c479bb48f462bb475f2cbb3eb000bae435a9bac6ac71ba932f03ba765521ba75ae73ba74bff6ba506113ba301858ba1aa519ba004ba2b9d74cd1b9c949d4b9b21282b98d4c4eb9858bbbb978f1bfb976c444b91232bfb8e9ba2cb8db78a7b8ad606fb8a2641cb8879f7eb83f69cfb8387008b832d350b7fafb32b79f83c1b7869644b77ac933b7630317b75a8078b758a4ccb7517068b749d50ab73b1576b737b8cab735bfc4b71bc867b6fad8c9b6dc7aa2b6c7113fb6c4937ab6ba5908b6a359dfb68b64efb678b10eb66d64e5b657f013b6394828b61f6ec1b5e0fc76b5a9d5c7b5a9bb0bb58b1f69b5784485b55eea9fb532ecb5
  | 7, 26 => 0xc4b98e87c47d91c9c4781f1fc46bd8f1c4076ef9c3f04a81c3c63a60c3bd0207c37c7019c367f158c3638169c360deafc3559500c326120fc2e7ba3dc276ebf2c26ca218c25db730c2542d04c21e29adc1fec366c1e7bfecc1a671b8c1a1f633c163ae78c1499ed7c0c4effcc0a94172c093eeb0c08b5834c08b2412c06f018dc058724dc035b94cc035a951c0324461bfd83e40bfcca165bfc1787dbfb7b101bf9fe90cbf9a57a2bf964610bf1f1ad9bed07255bea8933abe9b00bdbe766b2cbe3ae4efbe196fedbdb68d3fbd5cac81bd40c60fbd3004cebcf6abc1bcf03cf9bce7cab3bc8233d6bbfcd59abbee5835bbb8ea9dbbaadf54bb7c85dabb750997
  | 7, 27 => 0xcd8357a1cd7fe397cd52d7cdcd43454dcd32abd7cd19e6bdccd81dccccb788b8cc8dc158cc7b4a84cc5e9a47cc3c99e2cc1edf3acc0ce254cc095ef6cb9af471cb76685acb737e99cb69ce5eca7731c1ca5a23e2ca04774ec9e8e892c9ae3a29c9adb614c98e47ffc95e3942c9139cb6c90b667ac89f3d84c894367ec8728621c861da35c85246a6c7e4a5b2c7c895e2c7bfe43ec7aac422c748c8efc72611e6c71fc81ac707f8fbc6f2e5cac6d9a3e1c6d23c35c6ab0532c6a40ad0c69991a3c68acfd0c6315ab4c6033fdbc5d7cc46c5c197f6c5a7cf69c59edc33c59bb57ec595eb9fc57caec6c57a0d21c5777c92c524134fc4f3c18dc4cf2a05c4cca2ac
  | 7, 28 => 0xd4267159d42263ced41e742ed3ff0dd7d3b5450fd3a103ded394c8cad3822ae4d36c2b26d35e167ad357f73bd31fcf2ad2dcf882d2cc57a9d2cb527ed2b1199fd29a875cd28cfd03d28c47b6d28c41a5d278c520d25c6161d257e8b9d248728ed23b9873d228ce82d22491ded222218ed210ee89d1cce4d6d1bac628d1adc1ced16ebe10d16ca0bed15b4f61d0f46623d0dcc7b2d0bf30ead0b2fbe9d0649f16d02854a5d00843b7cffefdfbcfb93b24cf9403e9cf635938cf4c89aecf07a581cefaae3bcef553f0ceea398ccee52e48cee27a34cede2a67ced1b316ce9708dece8a9911ce7950edce694d57ce6005dece4a3ee5ce0b8329cdd3048acdafa167
  | 7, 29 => 0xdb05eb06dae684bfdab5fe11da7c49b4da7863c6da63a029da2fd49dda150cbbd9e0ee8ed9d3059ed9c9159dd9c23099d99d9646d98f9349d972e56bd96c09f3d95402cdd91a05bad8f58235d8ed43cdd8d69c0bd89e9302d8961c4ad87f7bb1d7fdd228d7f17e9ad7d5d77dd7b6e0f7d7b56500d7b4b64cd7a9a45ed7903dd2d782c216d74112a8d7192a45d6ed0a21d6ebfbb9d6bc1690d6985ab1d696b2b7d67e6aedd67cc18dd6446ddad63ad3d4d60da729d601042bd5e8ce0ad5e245bed5a5c189d579ee5dd54daf68d534ad55d4fb4e09d4ebe653d4e687ebd4d1f75fd4b0fdb3d4afcd4ad4a0abf6d456f126d44455f0d43ec294d43d5fdad43a869f
  | 7, 30 => 0xe124afe5e0df0310e0b79c92e0ac5e68e07a90f3e049889fe03bd2b0e0385a31e03769f1e016a831dffb111edfe94487dfe4abf0dfe3cf80df76cc13df5d53addf2abdc1df1c9f79df01c6fbdeeb28edded551a2deb7d212de9a374bde91cd35de90aec2de8ede08de84e780de7f93e3de64701fde5eb96ade27f28ede0908dcddf50938dddb82e6ddc853e3dd8fb99fdd8e4a38dd8d2398dd78be79dd5f1dfddd580b4fdd2c5403dd27bf43dd266498dd22f5f6dd01d912dcfab8a3dcd80bdadc8fc509dc8e32f7dc851221dc3a310bdc0dd368dbffb9c2dbcf7b96dbba46a7dba1d926db9ca71edb742ae2db73afb5db6164f5db580fabdb457889db35ee8b
  | 7, 31 => 0xe78a0d87e74263fce7207330e70bc3dbe6f32fdde6c9bcbee6b5d0e7e6aaed47e69dbe93e69551c9e6929aa0e66b18fae667f4b3e6653cdde65bb776e6538932e62b7722e62ad4fee604fcffe6044e4be5e191b6e5c70505e5ae65d4e59d96b3e597e9e9e5839e4fe55c90cce5465ba0e542f83be5159907e4b2c0f1e4a7316be493496fe46f7636e43bc7c0e4196bf2e3dd22d4e38df43de38d3472e385f4c2e381f648e33f4fa2e30df211e30d24a9e2f73a11e2f1f86ae2c8a1c0e2c7fed3e2b96760e25a3eb3e257e2a3e23a18e3e2299d8be21be6e1e1e9f8b2e1e4d452e1e47322e1db15ade1b40182e19b174de15a477ae1560784e1525651e13a07ff
  | 7, 32 => 0xef12d323eee8c584eee2b68feeb49d42eeb4623aeea663e9eea52543ee7bdcfeedf34286eded0371ede8a596edac0ba6ed9b54e1ed90dda1ed72248eed5e623aed580631ed510d1ded0a2527eccf72c1ecca3f74ecb36f5deca61c17ec83f7cfec7c8a23ec72facaec66c4b5ec540acdec3fa3efec20b13cebe60585ebd032e7eb9e7ab0eb9cb511eb496e81eb319ee3eb0ad6c0eb0a91f6eb076764eb01c5aeeab44034eaa65728ea5d6b67ea3d9d77e9ed8871e9ea32a0e9a6f243e96f829be964c3aee93d8c93e91e319ce8d9a884e8c4691de87b7b15e85a7ff3e83e6c7ce834313ee8336890e8336057e8227d93e7fd753fe7eb30e7e7e5d496e7a6b2c5
  | 7, 33 => 0xf6a9cb55f68b82c0f679ef35f66bbaeef6551701f644b462f61649e1f60f0f63f5f16f3af5c74da0f5a5397af59ef3f3f54d7692f542c7dcf53b122cf4f17eb3f4cc96aaf4b1a183f480ef67f4764a9ef446110cf43fd104f4375beef4081177f3a8a818f396896af391f779f3270447f31bd75af2c266d1f2be98a0f2ae1992f2aad64cf29d812ff21bf636f202be39f1e29650f1be5d64f1b88d83f1a07edff18668c1f17ddda3f14f1966f1350785f12d7b23f101fc6ef0c29b51f0c0f18af0be3d76f0b6b375f091b573f0857a5ff06592d0f0652044f041e202f0257b6bf0029d09efee9e1aefbe885fefae6c75efa50aa1ef520e25ef335fc1ef2e9b0f
  | 7, 34 => 0xfd3d97d4fcef1659fcecae0dfcbcc840fc8bca0cfc82180dfc7e07e0fc6fe64ffc677da8fc62abdbfc510e04fc3c9b70fc2e6ad5fbdefb6afbc7748afbc60337fb9a1774fb968ed4fb8809b0fb795988fb359f15fafaf9abfaf397f8fae284f3fad06e74fa9bc2dbfa9b93c2fa7dd52dfa4e432ffa3c0438fa2afac7fa11d0d1f9c6c469f9b18f7af9ad7989f992851ef9611aa0f955981ff92dd199f8fe698af8d86259f8bdab42f8b0fcf5f8b07366f895c760f880c6d4f8677c43f864dc77f848f742f833c14bf833943df7b1d95df7a99bfff781f8a4f769155bf75cf226f7568747f73c38f1f72ec109f72c243af71b63a0f6f0fbb0f6bcfca1f6b5bc52
  | 7, 35 => 0xfffea3a6fff69ef7ffaa18f5ff92aea0ff926020ff7d1322ff69c4ecff57afedff3d1588ff346d30ff13387bff123350ff083ac1ff0402b5fe6faf54fe69f639fe5029c1fe236c5afe15900afe0c6896fdf0164bfdc21c52fda10017fd9b3fbbfd6ada13fd59b047fd536d0d
  | 8, 0 => 0x1a28899f19b15e681983ef5b195241561867ad14180356601703b38d15dadce1155b070714c25be714b7efae14755aa714445611141f8fdd12fd05a512a036a6128177ed126f593f126ac74e11f546a611ecc40711c9fc59116ebe31111d5c6110eee49c10bcd6ce10af5719106f5f361053e4240f970d4b0f1c517e0ecd7e060ea161b30e62c7b30de1f81f0db6ae630d7b98300cf6d6570cd29d6b0b8d2fd30b8bbf6b0b19a1d30b198ec00b0c603f09d69a710954eda10907828d082f241e0801277907cb40340790ca2a0701029105fae74d058c8cb80499b2c10451cc9a0426a5410295a90b026f3bc201c0cf2f00ae733b00851c91003d46f1002f4827
  | 8, 1 => 0x33ac4949327c9e7a3265f799321505a531b30d7c315f0dca313507a630d6b16930a33131307f0a6530797d6f3002663c2fd35fd92f32ef852ee5f83b2ea7d59d2e590e9f2df05a092d7c3bfb2d6782ad2d54bb612c4d451b2b5379482ad82ba32ad2a9b429e93d172990644b28f2496d2870704727a4a97827928aca27819342276f815f26c74c0625e008592547379b24f1d90e24ba3ed6249d63ef241a19e723d4986c23318113225227cd2238b79e220a9a9b2205790021a9023c212bd53220bd10b42019f95b1feab86f1f96edc61f28e87e1eb180c41eaec2be1d42c60e1c7f660e1c1160c61c02e4e51ae554351a6beff41a52295d1a51558f1a442660
  | 8, 2 => 0x4fc5f4ae4ed214934d2e4be94cae6cf64c8d80f44c50a0f34c1021324bba970049e5240849dfd61949af1127499102a1497b0913496c216e48a30f48482cc71147e5621747aec13b4749554c4716cec6470ecdb246cd9c50464f440645d1eda1455fb1d0443935d243cb072843a4cbbe42a809fe41cd32dd414c634940fd5c8940f62fdf3ff1a89f3fd89f2f3e0800243dd633843da3a9703da141243d41059b3d084ce73cc117773bcc4b8e3b6b92a33ac2284139a4d20d3913ae5c3901bab438f6b3ae3860df7e380b1a5e37a8b67b376a4f69368987d2363bc04336209e1535efa54335d7bc183578c84e35672767352b3a5934f9221f34bca48e33c0c900
  | 8, 3 => 0x6bd02c766b58cb236b3d020a6aeac5db69a97cd669904ec9697c39836952e2d969415288690b0d3968b3dea467f04f8667af13ba6722ad006716b47367108e52670bfc61664a2e4d6616fde36608c41365962e4f655e0be1643af6726438425e6430b85d63ff7f4763716914630363cc62a89ff762887401618ad0a16162aa7e5fb55da95f938c875e6214035d6720f55c6c86d75b1760205a24f22f5975055f58bcfd2356cff38d56c6698056a65876567ab1f456713ef9562852a05619d07f55a8d8d0552e066a5514da2a53fe5b6453ebb6ee53d943355390ad19533d435d52c6dafb52652dd5523d92dd51529dc450c1bb7d509f8ca3509cfade5046c442
  | 8, 4 => 0x8ed4acb68e349d828dbf9f568dbaa4a18d4f66ca8cbedd858cb80d3c8cac4f718c0b847c8b9a7c8c8b607f798b1d15ca8a90da5689d6b791895dd9a18911bc2488f2ca4188a3b6dc877f470c86f64709868acfaf85e77d9d85db42898544664484d2c17584d0ab2d84689b4d84135e9584013fe783b31a7d8397492683490ab0824ebd7681a9d2f7813bcdaf8128f3f37fbb0c1d7f82a65d7e67abc27db0481d7c40e7c27c1b05047b5a16757a98c0657a7938dc779b444e773a3b4c76abcfae7596bf2d75910ad3759045d874b31bd7745985b37278be2071e3fb216f9675c96f36b6b86ef35e706ee55b736ec8ad956d6ed5cb6c96dad26c7692176bf88c41
  | 8, 5 => 0xa7de7870a7420870a737f872a70cc526a64e8b36a61c3eeda5ef21d7a5dd0329a54e664ba505125fa429100fa404d723a3bd12ada38fee89a3091510a304b735a2729855a26835d3a1eb8460a1ea2ffda1cf80fca039bc459fb89e4d9f9b20929f574e1a9ec303e29e34edaf9dc6e8679d3b975e9c08a19f9bea8a5f9b87d20b9b8406529b2022439a8d182a9a80d3c49a7af97c9a31aaa69a02cdee99f9d8c398c8770b97de63a897b3be8397a2ad88977c745d967edfc8966e67f095d3ae3195c8700795a7016595546bd094ffe11f9492ddb294213f9093a06ffc938081be9244de8391bd45d2913e368f911bcb619021fca58f9730f68f95124e8f66a91b
  | 8, 6 => 0xbf942fc8bf75efa6bed6e330bec4c482be769f18be05b1b9bd87abe3bd541193bd124211bcc844cbbcc7244bbbec788ebb32f41db9c192a0b96ac126b940c30cb8db3bf4b83b37d1b7f96484b7ba7b55b7a61d85b7794bf6b7254df1b6e02c80b6b375dab5ec2866b5bdd37bb55eea9fb535655eb3c7f7b0b35ff266b319f043b275c1e6b25ec8e9b259a973b1d8d9dfb1838f47b158ad0fb14a7c74b0b62913b0b06ff8aff87daeaf359018af1d0a4eae9fb3e9adf473f8ad1f9a1cac94bceeac584a90abf80939aba7945fab8e1314ab75d046ab042501aabb0592aa70fe3da99d0106a9536d8da906a98fa8fc3611a8f48ae1a8558922a831e22ca7e56db2
  | 8, 7 => 0xddb2f137dd44ebefdcef9f1bdc64a835dc5b1b28db9c4d56db2c04c2db27b5cbdafd40e0dadd5957dab6ff36da5e734ed9f67adfd7fdd228d7000549d676da41d544585fd4c65289d4b4a79ed48d31c6d428db12d35f5289d2f10dc8d2c7c583d277431ed20f18d0d1c37e0ed111535ad0bc3a17d045e814cff609b7cf54f589cee4c42bcedaf033ce904c00ce63f497cdef810bcccd458fcca5cfb7cb78c448cb5387c3cb41d630cad7f953ca5896e9c9983151c972257ac8bac5fac88323f1c7fd48dcc7b80108c7abb727c634e73dc5af49adc52d073fc52293c1c5164b1ec242cba7c2157f87c18ac36bc1522335c11b76cfc02126d4c016ba9bbfa320fe
  | 8, 8 => 0xfc4e4806fc3c9b70fbadfa39fba0a51cfb1f0ac0faa3a2ccfa359d84f9ee12aff8efc2edf7af6be0f7a272fef593f6c5f4c886ecf4b6683ef46969daf42e45c1f39ec08ff303e5cdf26d989ff24622c7f1de1c4af1dccc71f0a9d6b2f05ab396f0522384ef073491eeca28f2ee9b0dd6edacebaceda087bded1325f4ece124ddeccf062fec9f0221ec58a0dbec4ae460ec4713e2ebc575f6eb1c83beeb05af72eaac3b0bea15debbe9f914b3e9f6ba3be9877a69e7c6b1e2e7baf5ffe76e1fb8e72b167be6fe5703e6044e4be5f93c5de50fa160e50d18f3e46085a1e4386609e3bfbaace1f09bdde1b11c47e1120fd1df0b1436de77eca4de2570bcddce86ee
  | 8, 9 => 0xffe6185cff89d50dff123350feeb374ffee14d72febb539efe96364ffe3e3619fdf4a2a0fdb187fa
  | 9, 0 => 0xfe971ab2f9554771ee12c54de5f2c308c708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b40748eeb158ad0fb03b1c5fa4234630a0e187959437159c9393fe438ff96af68f8b65ae8302b3d669904ec95d017f515a785beb4e31041e46d95771448b58423ef2c9303e51fe3b3ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6a81440a000014420481400000000000080002058853010000c0b19260c000000000003000c2992031830000605909301ec8800b082802dd069413250023aca18205203000000000000700000000000080026416424c07b02082c20200f648405885400003288480c602dd06941435018000002c409028000000006103ec9080b10a80dd8214162110000000000000040011925006301000000910a4080046414028c15ba0d28264a0300000059012050000000000005d821416211018004c82c429808000000000009
  | 1 => 0x1020301c6000036416324c18000000c051008019432406306000b20b19260c0060085018c040000000000018001a500853010000c0b18260000001412108140000014011028000001812205000aa2a0146000006941434c1800001aa0310280145510c9306000004201440a0000085018804000002c62903000000008410a002880b19260000504c9210c0000a0a88649830000021484205000000b10a40200650c1028c0000ca99203183000000080a201000004090840a0035481028c1800c228264983000000008110a
  | 2 => 0xa089040a00000000000280000280429008000005884205000b20b1926000046416324c00000010203102801813240a3060010a0b1086000036484018c1800c099203183001943040a3060000000000016000014402481400409aa4218300181510c930600034a219260000624c1018c1800c0a8864980000c11540a300000344081c60c0000000000014000d2826498300006058813000000000014214000009401881400c2982031830019432406300000000b19240c0032416204c18000000c05102800d905006301
  | 3 => 0x308a0992600000000000003c008c8a8051800000020485205000140b1826000050545324c180000102071000000001802205000000000420600204c9018c00000001409102800852100e30000004030146020046454008c040020880051808019530484306003024201c6000035406028c18000000020081801592050d306001b20b10a6020026406038c1800429aa421830000015002201001026280c60c0020544324c1800a09aa421830000051481205000000000c2140006416214c04008c928031830001a50484300
  | 4 => 0x1924a80c60c0021544324c00004aa1a031830014150085301001020b21a60c0010016104c040003014071800000000806201002820b19260c0036484028c18008482c2018080006058c9300002800b10a602000008102881400c49820518300181520c530000308a498260c0000000028414000000000003001853040a306000008480c4020030485210c00000d28a84980800952500630600000a221240a000008501881400408140718000141510c930000034a099260000504c9210c18000000c071000010900806301
  | 5 => 0xaa6481460000604c9018c00006a9020518000145510c9300001024290860c0042415018c040040a8864980000840588530000000a02124020006944324c18000d102071800000000006105000000500c40a006150d018c18000c928031830000021402201001b20b19260000604d5210c180040a8a8698300185504c9306000000501c4000000016424804000028864900001895050d3060018a0301460c00610c9028c18004a98203183000814340a306001028680c60c001640a038c00004098a05183000001540a205
  | 6 => 0x300a2a126020021402018c04000c928031800008505884306001026480c60c0020416324c18006482c40980000000000210a0012a4a00c600006150d028c1800caa1203180800d920406306001b24290860c0030406028c1800000a8051030000025406201001aa030146000050485210c18002a8a8051830010d0180a306002880b19260c006050d028c1800c0a1a0318300081354853060021a0b10260c0031416204c18000028a849008000a0590d3060000c0b21a60c0036416204c0000c0908051830018121006306
  | 7 => 0x10a4201c60c0061149304c00008c82c629800018121006300000002a01440a0050416324c00006080c05180000c12540630600082848806020010540214c04004090a421800010d254063060028aa210260c0006406028c04004299242183000d92040a306003086a90260c0046494018c14006ca824218300195304853060032a8690a60c000009401880400c2192051800000a058c13060000c0b18260c00624c5028c18000002805102801812100e306003026a9086000021544324c1800c0a9286983001813240a300
  | 8 => 0x302a418a60c006250d018c1800a2a8840980000815250d30600034a090860c0000040028804000020205102800002140a2050032a8690860c0020416324c00002a8a801180801845250d306001020301460c0000000000000000010209102800950080630100302420146000000144424804000102c849808008405885306000aa608146000000095018814000a82803180800000000000e000008080c40a0035416204c18000a90a03180801412148430000328428046020036416204c1800c2a828698300145058c9306
  | 9 => 0x8681440c0000055028818006ca8840983000c12148430600102a299260c00001413248000042a1a4218300041058403010000c0501c60c00610d5204c00004a99203183000810180a3000002a8480c6020000040018804004282c20180800c90180a30600000a0a1240a0036416204c04004099205183001894340a30600292a298260c0000049120814004298a421830014143484306002826290860c002040a038c18004080c07183000d951481306000000000001a000000031442c000302c409830001a1000a301
  | 10 => 0xb18240c00000c90288180000282849008000050484200000000009020a000005500880400001aa0510000000520c5200000000001c20000000d5204818000000042082800000590d206000000010a2020000144204800000010a421030000005881206000006490840c00001091048040000182051030000050484206000006480c40c000008501880000002120110080000204c9206000004081440000000c1028800000010242900000002040620000000a219240c00000950188000000000408828000030406206
  | 11 => 0x4081440c0000084018800000018a05100000002040e206000008690a40c00000c5214818000021a421030000035481200000000021220a00000d5028818000000c051030000010440201000006a90840c0000000100404000028264903000000180a20000000a299240c0000145304800000002c60900000000280e20600000a4a1a40c0000081008804000000080882800003040620000000848804020000141434818000028a869030000021484200000004a00c4000000081210800000000003080800002140e200
  | 12 => 0x2a0144000000149304818000010203103000003540620000000a298240c0000016204804000019242900000005048520100000428144000000000214414000018a031000000005006201000004a80c40c000009401881800001aa429000000021406206000004098a4000000016100804000002c649000000005885200000000a80c40200000410088040000102429030000030485206000000009220a00000c1210818000000c071030000005841201000000b10240000000550288000000108071030000000012105
  | 13 => 0x4201c40000000c50288180000000828828000035485206000006a80c40c0000084018818000010242103000000000910500000609084000000085100804000028a64900000002140a206000000000420a00000400088040000192031000000000005105000008680c40c0000041018804000018a0310300000204c920000000a49824000000081434818000010262903000002100a20000000a418a40c0000095008804000028a409000000005884200000000019220000000000284040000102031008000021006205
  | 14 => 0x1420c00000003044180000000050800000000109101000000021a20c000000032441800000004088300000000c5106000000010220200000000184180000000030800000005885206000004a8804020000016210818000029262903000005108120600000a21024020000095104804000010a2090080000058c5200000006490840000000d5210800000028a40903000002100a206000006090a40000000c9214818000018a421030000000041101000004281c40c00000c90288000000082051008000000002101
  | 15 => 0x182200000000021440000000004208000000000c5100000000010a20c00000000384180000000420830000000081100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0xa0280a130900c220506038200f0280c1c0d060180e0b050241007030040a04018080200
  | 5, 1 => 0x200f0a85c2c15
  | 6, 0 => 0x1a0cc6431180bc5c2d160ac54291409c3426128903c2311084401f0f0003a1c0d8683218
  | 6, 1 => 0x238d80046228748843210e4822f200fc7c281f0a47a231e09c76041d0e428381b8d86a23
  | 6, 2 => 0x2d91cb44d1e16476582b958aa1c2a0fca614231486c51121409e0d271349800259289248
  | 6, 3 => 0x311b0d63d299a83e36111a4d02333998ca640f18c8c6230974c05f2f174345c2a8a02829
  | 6, 4 => 0x409b90027001fcfc393e9f0b87b3d13cf278181dcec753a1cc64723888ce06f370b8da6d
  | 6, 5 => 0xfa45208f470f4ec211b2111a534622c868a4480cb82e2c9dc848843a190a3e4220d047d
  | 6, 6 => 0x4c94076982ca5c3c4d4b140b095409246c8320a4cba854a150bc553f24c7a303c88d2400
  | 6, 7 => 0x290b6a351284500d11a805c9f2da793a414e26cd6002d97c80552d16534980f9b46c3d
  | 6, 8 => 0x55990463a178f400aa2eaa46aa35414c5028101d06ca01b0614e66162983e60450f472a5
  | 6, 9 => 0x2fad88c53248a16a583308400462cad166b258884bab057ab8883b162b45c0c560a0e61d
  | 6, 10 => 0x1b1cd884a61b08c6c1601ad7e501416d7c9b5eaf176ba0f881720012ae09ab745a5d560d
  | 6, 11 => 0x318c59a1c0ca8172cc2c89d86cb6516592332d8a18059003217c0063a906c00630e58a36
  | 6, 12 => 0x58b507eaf4908da639231415c29118f06c321c0a0e6d266345a0cf6480c1a1c670e450bd
  | 6, 13 => 0x69a01a5e26b70fe970ea81b64930811a00347904d6da0f0e1b2016c35dac590a3546cd2
  | 6, 14 => 0x2002560e2148f554c40f1887a4d6096cba7170a81c0df0494dbc0d131251661118008cdd
  | 6, 15 => 0x2e13c00e713868bae9432b828365b2a940e81218dcee600248f89265395c8e30fa483cc7
  | 6, 16 => 0x8f8b4da0a23c782f0d3c9e23178215de042ca09c22e138e5dc00768c5d8147583458ea
  | 6, 17 => 0x7ca0c745d0dbe06c1f550e0a6380f3dc42f64c211ea360d90cd68d7a2643ef32e0d8e60d
  | 6, 18 => 0x7f0688ee47e9acba8b7e21c1a923e824b6f5310ec90552d2084e29500ec28fb003e89a50
  | 6, 19 => 0x2f830b2c9199644e23459e49439159983e018189e05011e89c8ee80040040927f834468e
  | 6, 20 => 0x2eb943e4a1f38cb444849043a404c8be1107562d81b065abe524907098d0305820b0a031
  | 6, 21 => 0x390d8c8462b988606b0d19812210f929550c20bf9440c858a0da92314293c426e884721a
  | 6, 22 => 0x1410141110e8e4d7102e0da1e24179aca00d1d94a1c272c3f0eeea41001242886a385029
  | 6, 23 => 0x8baae0ea68b141624f49b286f15820003a2f008c62834898506312232bc4e435f1116302
  | 6, 24 => 0x8e435411b2cc68b6922e1543424280d8a7191022230ef400f01a472ab748e313e80c8d13
  | 6, 25 => 0x2188d4c4a491743062358f540aa3fa51b71f6c4780066008d8831d819de2c1831068e273
  | 6, 26 => 0x70abc872137b55c0b5580ec3d20209050862418f59e5b1d0743c7f68a4886973d43d2449
  | 6, 27 => 0x24a2c46006849a4a5590850e493658c0b8235b4901aa00a034f6188fc8ce6d73a488826a
  | 6, 28 => 0x358c654364906940b41e384305b5724a372972ca07a3920c964e5045801241e889e1df23
  | 6, 29 => 0x5e118bb310632d70751c0f41330868da5ea00e4b8a714919046d2d103ba580000804012b
  | 6, 30 => 0x17bc812fa2e8f8403b3798819351e8321262150d84680148006d348ca4c282f99b65d332
  | 6, 31 => 0x5c8be6e5026c29301d5b451b64925c9843340e0da06006eb08f9368547db620140513000
  | 6, 32 => 0x30b68513b0090800360f80e745a1418c19379c24801365b4e5c40d9c4401abe94000e400
  | 6, 33 => 0x9eae4b22c000c5fb3c
  | 7, 0 => 0xa5174a740994e8bd490022c48b4a09de913aa38028c5da2d1287424c5051d40004fe7cb4
  | 7, 1 => 0x142c291561e8b6875554d52a3531b52275524c5440112a817a9eb40050e9d4da652da2b4
  | 7, 2 => 0x5a176caaab258e9627acd88ee0045d06c360004eabf48a5d7abb5cadad2b548acd62ae39
  | 7, 3 => 0xedb5528eb65ad1d48afda83a8d9fac2834baf51ed34b00556c28baada0c65db3d044f66
  | 7, 4 => 0x122a6254d54d31543da817ae959a58f6d96cb9d5ae424b8d19521eb0dc2de27b7262b764
  | 7, 5 => 0x1b000868da651ae05d9d5ee9f625a5eaf375bc5dd1cd047546ec53255c0721e9d51c8775
  | 7, 6 => 0x9d10eeb6f1206b040025606ab8021d5450b0bf89ea81abf506fb510e8b6848b0a55af879
  | 7, 7 => 0x3407a2721aa88766a45bca774c4aa68741a4802da1dc461ec868bfe1ab585c260d028e
  | 7, 8 => 0x3cdda9791af80ec94d54e431ea0c06385170c6a3aeb5c9fe32ecb01b0007aab13da7178a
  | 7, 9 => 0x4765eab962ed36d370b0565524a0a2045d78b422f2a5d548332800a1e4eed12ae0905192
  | 7, 10 => 0xaa832aaa9a088ef7518d11a837fcdd54828ea98e73562b585296a90a664488e49662bd43
  | 7, 11 => 0xcb6887368255e33e1dd0ad3405eaf9788795af5268775cfe796146cee362424ce5111d7e
  | 7, 12 => 0xbe57073710d1756983a40e44eb045e36e25eb6d56aa8dc892ae3631ee92e788d19288653
  | 7, 13 => 0xa826314a916d585166b46168347d3d074d5a3252e8836d2ded60c5a0d929e5da0d06839c
  | 7, 14 => 0xa52c27e81d4eb311a4d5d56d98255eab0b5fd48f56970a1658079340b40f385476a2c28d
  | 7, 15 => 0xc2e67679f256cb5bb1af9f11d44ae5db617ca1a3b07afd70775aabca51969432f10c2982
  | 7, 16 => 0xd662c94d01ed36e964cea18d0d054ddb3f76580f71a23ae263598baa97569430eed16976
  | 7, 17 => 0x4762eb22413e034e4a5860ee36d45dd0db96d994c8796476d9f61d40ed401b1a02ae8d7d
  | 7, 18 => 0x1b14f3bb9345f46c43475a4ba28bf8e47ba8cb46ac81446d832443dc5710368b9dd36e00
  | 7, 19 => 0xb36533941a263777b12c9740146dd5baff9dc15d51c53b8a2d301a219668dac473411c2f
  | 7, 20 => 0xcb6787bb1ceeb2ab4babaaac371a0d11308e5823a865e1ce344fbcb8ebd1d4101d4d685d
  | 7, 21 => 0x2f6b873a9aa00363518951ad971a25c56942a0a629961a597b1a00ce1791ab45823956b4
  | 7, 22 => 0xa480354abae171694bd68e625aad55bea28e5a522e0ab475511d3ad0532d340476f56959
  | 7, 23 => 0x46d06c6d0a1ec77c8ed7cc8bbbe4750ca7472ece83a20dfebe7f3fd7d92e3becbe756966
  | 7, 24 => 0xbaf0e81b1a1aa58b555a5b05eaaa0534bbc2a6d82ed43e0dff81aa8c050b37031d273b3f
  | 7, 25 => 0xc5b438c2ce2976db44d4a60b23de23416800d39deb940a6ad0bca09d0503a5dcc8767564
  | 7, 26 => 0x14d253ad9d06b349b2b40a61a1214f8e1da862aed610eb42f2005a6483b65a1aa68d71
  | 7, 27 => 0x54a60a7a6b6aa6d98d34343657cc1ad34224ad70925bfe4d56ebc825600bb865a09ea17f
  | 7, 28 => 0x46d0ef974255c32d3ee550c9585b4ad37a53b7892b241068528e1d1712b3dabbae5a9355
  | 7, 29 => 0xe5d532624a8dc801892ee36a912a8dd683b9a664d1a8bb1aa4bb84b866325712cd339414
  | 7, 30 => 0x40b42837fcdd9b9814b3343053e0489086aaba6fb7b51dd4e84f51d1176e05e3ca39694c
  | 7, 31 => 0xb5f1c29752f2aca73f16dc494819d0e79a8dc1d7e7f3ab3262aa3dcb7051b3f470755414
  | 7, 32 => 0xb69e6ab4dab636e36faad304f96aceaa8755b05551750492c31a4745d22ffaee34fe24d1
  | 7, 33 => 0xb8aa6e1aa0eaa82881065269b74548829b50b1d0c73afacad1a14da89063477a5dd51c46
  | 7, 34 => 0x54ebd1d77c723a92d031d575a4aac80ef3cea1e391d44aae5aac98a39768366d4a4b3d40
  | 7, 35 => 0x6800945d0010d8b71af22f4ad1c4d234d53a0d6689cb255c37dadd1106a143d714e8839
  | 7, 36 => 0x47050878d1ed229348d6d001b7ee7a3b2142a5d0e74b0c364ea053a0d56aa4a476503548
  | 7, 37 => 0xc2d270361aaeeef95558076e36cbb50e963da209f1783c688331ac00635a13a29cc8a74b
  | 7, 38 => 0x4771ecf4720d42d1551ef37265daae0aab6c4c6272978c2aa6ecb01756f938cd9ad36268
  | 7, 39 => 0xcc8003b85a62aee15ca866ea6a9e8aa769d013cfb2092aaf0b9081d8800a614475d2a355
  | 7, 40 => 0xabd7d1c0da0aa8a774a80756814c864f3ad1298036d55afeb0344a40dfc8396aad7f2d72
  | 7, 41 => 0xb12a4018500556a853a8d996996af2aae96513800956f5a0929948255cf62534c5d6f8b4
  | 7, 42 => 0xc2ac32d59b351efc8dd7e47065dae97b494d0a036999e5a2ad1741be57c2940a5d12d13f
  | 7, 43 => 0xb55c07baa6810ec955a3ad2864aa3a63795cce56283beddaaa8f749febda35c4722c8f72
  | 7, 44 => 0xa0d703a8ea589fa14f0010d1643b5f069b48d450369705a0775f96a090f92b4a02ac4963
  | 7, 45 => 0x8d54da05de4ec73b74a02d0bbbbd656d315ed351e965e13d12c994a311f04b4b9a627568
  | 7, 46 => 0xb934363719d2d3a568e0ac00196a3542914b5a5c6d9b1cfefc7b9b895da8361b869ee346
  | 7, 47 => 0x2d11dd0e3edf2568b200225c0580777943aaaa4065eafd2274279d53f4d4b29a3769d0
  | 7, 48 => 0x68546df9da0dfeeb55ba94eaa001ed0c0164b5976835d2ed231f9de180e9600cedfeff81
  | 7, 49 => 0x549283b41a697a8f46b567a83645a090945d895da976cc112b2453bb22d1d43ae09c8600
  | 7, 50 => 0x896036b7c586b2d93a122a45cb4685c282a95a6a00155bb6c7196daae533a5dd30934571
  | 7, 51 => 0x1e92b420ca123953d3b8aaf8d3ac2ec71f6edc96569cd298530614b6e4abf0aa35c70614
  | 7, 52 => 0xc1e0e8681a38033faba766c5db6a2d18f253b8448bc7913d6eab95472d11d9e3cd6b2dbd
  | 7, 53 => 0x4753356811c892b3a2ade2f6bd113d56ab9ea4efd5341e1f52f79a99050864ab6cfd1db7
  | 7, 54 => 0x2040141a7e50bb415a5db11ce46dc4864a250244f4d170748c5da19e682a929ad2ea4a
  | 7, 55 => 0x55d5530b4bfb427ea9d55878627b75fed150c100e953a1cb40004a018f69698a171a8b55
  | 7, 56 => 0xa0dd76fa1c1df07a1dd55d6ad9f2f6bf521425525697fbae03997fc6d0ee2b00d128a76b
  | 7, 57 => 0x476c0288e475270b710a7089576b4d56ab8bbfdc531bcdadc6d800e95569bad00262eb43
  | 7, 58 => 0xd65b283caacdb6e3abdcd575976ba9e69227002a49571d9976e2392550358005a09d1c3d
  | 7, 59 => 0xa0f1a2596a48e428aabedd029a5e41051d43dd6c49593408837eaa2562eaf12aaa2e9d9d
  | 7, 60 => 0xdd2d39943c980275435a3427c0055d5682b0c1a609439aad20ba5d9f554c7d4b88f7976b
  | 7, 61 => 0xa62d355ac251743baca1a071b4368d16888b9d262ecaba5d1b718d5a7528614d654ad167
  | 7, 62 => 0x29d66c3415a23b5fa5d8c4b63761ea384e00a55541b9cc6d56e35947658f343aaa6283b1
  | 7, 63 => 0xa9069a15447546e3855523b37c2a080ee9835a566ab6129928ba00b453035c655dcb1a1d
  | 7, 64 => 0xa0d4155542ed9ae81acd552aab4acd42908eddad29940a82a72e8e000503b52aaec8a755
  | 7, 65 => 0xdf6b3a583001a2cd654c506f85eb889e93af1cde761aa1ed22adcfa5a38bd3f4758d1764
  | 7, 66 => 0xa061b76d0586c6874dd9f2ede8e475d1697cc2db1176c2f636c97146cfc2996d7d437824
  | 7, 67 => 0x46d1d1d5c007207ab40a2af05440ea3a9b4021c6aff7cd78bb3a9812616d95029e76d0a0
  | 7, 68 => 0x5a5269940b82d383b1ceda03b553434326479f10ca764a1d4d1758bae3fa7682f12b7698
  | 7, 69 => 0xa0a6001aa6894f425da3ce91ba23c8b91d5ea0da27581aa17aa28eb8eb2b253ced943595
  | 7, 70 => 0x70aa397a5ebc4e8e005c2ccb41205102b412578a743bb5d0297813e728800
  | 8, 0 => 0xef2d3ac4aef54f4741ee97bb9d9eb76ec3dbe076fb5d925763aa4aebf5b47d52554c95d5
  | 8, 1 => 0xb0dc895a229d86e5dcebf57b1dd5a71001c4e075bbfc0f058683d8b975bae39ef75ac3df
  | 8, 2 => 0xf2f7fb5d8b0f6bcd57e278fc3e5e0792c24ad178ae5e3e277401c0f16891ddf29f87bab4
  | 8, 3 => 0xea92aa7e0eef611de0edf9bbbdc2f782c3c0ef777c957ee76d1c8defd86e41da9d4fb400
  | 8, 4 => 0xcb757c614f3f0029d8b0f8babd7d1d4fb5daf0797addfe076bb800ef7951bdaf254f81e3
  | 8, 5 => 0xf1d87b5e2a9f57cbe3e254fbddaf079fc5e42512b81e6eb68b47dfebf66a7e64712bb112
  | 8, 6 => 0xa9f8ee5daa9d4d1ba3ee85095e6b08772dd5ed78347e7f2713abd6a9f74944ad175fbb96
  | 8, 7 => 0xec7874772a98749553ee92b47d9b0f03c9d6ef87495a2ed75bb3d646f7fbf61e0767b5d9
  | 8, 8 => 0xeff6fb9dff27872de6f2f003b57ec77c95c0e25cbcddceed5f8172f2785684aec78b464a
  | 8, 9 => 0xb0f9ac25ee0772abd6e07874757ef76781d6f1f03bbde25773c5dbb0a391b61eff7c29c0
  | 8, 10 => 0x2577bafddec5c91dd5ec79ec3d8f0f0095dbd1dcb4712eaa3bbfa3e0782a68d25703bfe5
  | 8, 11 => 0xeb78fbdd6b0f8f45e2ebf9ea7a3e268c95e2a9f97b755ed587b972ed76bb553eb55781e1
  | 8, 12 => 0xeaf6895dbeee8aae4ad1756c3a3eff5babd989773bbd54779faab4eff5b8961f192babe0
  | 8, 13 => 0x2575ea7daed79c95c0ed75c73daeead3bbd6b092bb5552579bbd12ebf73ca39eb71381de
  | 8, 14 => 0x2577fc7dae277c01e2abf1345daa9f94a753f25cbbbdaebf13bbe3d1e8bbbe5b0f57b0b4
  | 8, 15 => 0xeb703ce4a2579095dfa9f674512f292bc3e6d192bc200e255fcfe4a9f77afa2e076bc7d7
  | 8, 16 => 0xeff983bd8d1f83bfdb46f9aa7dfab92bbbd7ead5ec21df3f8bb5c0a9f009553eaf67c9c4
  | 8, 17 => 0xd1d07ac8decf7ec34125756c3e7b978745a3a9f87ac00f0f5aab12ef76495d5b0d849561
  | 8, 18 => 0x347725a782c21dd1f7fade1
  | 9, 0 => 0x891283a4a46a343b12252351b120ea351a1d0e87625120ec483a8d0e8743a1d0ea351a8d
  | 9, 1 => 0x892362512
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 2 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 3 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 4 => checkCutEntry dom_46 roots_46 7 s ws hint
  | 5 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 6 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 7 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 8 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 9 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 10 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 11 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 12 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 13 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 14 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 15 => checkCutEntry dom_25 roots_25 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 27 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 27 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_256 : ∀ i, 256 ≤ i → i < 259 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 256 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 259 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256)))))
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
private theorem z7_336 : ∀ i, 336 ≤ i → i < 351 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 336 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 351 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336)))))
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
private theorem z8_96 : ∀ i, 96 ≤ i → i < 108 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 96 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 108 → Z 8 i = true := (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 13 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (18379132973397757130 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [10]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [11, 3]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [15, 12]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_132778__k11_aux

theorem PEqualNP.Outside.V_meta_132778__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379132973397757130 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379132973397757130 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132778__k11_aux.upper, PEqualNP.Outside.V_meta_132778__k11_aux.lower⟩
