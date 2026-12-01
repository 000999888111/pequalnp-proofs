import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95944__k11_aux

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

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x757777707577777077777770777777707577777075777770777777707777777
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0x55505ff0f5fffff0fff0fff0fffffff055505ff0f5fffff0fff0fff0fffffff
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x577057777777777077707777777777705770577777777770777077777777777
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x555057707577777077707770777777705550577075777770777077707777777
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_95
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (28, 12), (15, 13), (29, 13), (15, 14), (30, 14), (19, 17), (19, 18), (28, 20), (23, 21), (29, 21), (85, 21), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (27, 26), (30, 26), (67, 65), (67, 66), (71, 69), (85, 69), (71, 70), (75, 73), (75, 74), (92, 76), (79, 77), (93, 77), (79, 78), (94, 78), (83, 81), (85, 81), (83, 82), (85, 84), (92, 84), (87, 86), (94, 86), (92, 88), (91, 89), (93, 89), (91, 90), (94, 90)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 28, 15, 29, 15, 30, 19, 19, 28, 23, 29, 85, 23, 30, 28, 27, 29, 27, 30, 67, 67, 71, 85, 71, 75, 75, 92, 79, 93, 79, 94, 83, 85, 83, 85, 92, 87, 94, 92, 91, 93, 91, 94]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 12, 13, 13, 14, 14, 17, 18, 20, 21, 21, 21, 22, 22, 24, 25, 25, 26, 26, 65, 66, 69, 69, 70, 73, 74, 76, 77, 77, 78, 78, 81, 81, 82, 84, 84, 86, 86, 88, 89, 89, 90, 90]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [87202046476545]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe43647d8
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff0000f0f0f0f000000000f0f0f0f0ff00ff0000000000ff00ff00f0f0000000000000f0f00000cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x34a886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffa88fffd40afaf9cafe7ccfd0fe0fca7f0afaa88afe540d65d77d65ebf72f77f73dbbfffffff010000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff000fff800078f9c07e7ccf80fe0f807f007800007e000c64c52c6162a30332d31c995ffffff000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 7 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 7 := S_95.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(28, 12), (44, 12), (29, 13), (45, 13), (28, 20), (29, 21), (85, 21), (28, 24), (29, 25), (44, 36), (45, 37), (44, 40), (45, 41), (105, 41), (113, 49), (60, 52), (61, 53), (117, 53), (60, 56), (61, 57), (121, 57), (85, 69), (105, 73), (92, 76), (108, 76), (93, 77), (109, 77), (85, 81), (113, 81), (85, 84), (92, 84), (92, 88), (93, 89), (121, 89), (105, 97), (113, 97), (108, 100), (109, 101), (117, 101), (105, 104), (108, 104), (113, 112), (117, 116), (124, 116), (121, 120), (124, 120)]
def r1sG : List Nat := [28, 44, 29, 45, 28, 29, 85, 28, 29, 44, 45, 44, 45, 105, 113, 60, 61, 117, 60, 61, 121, 85, 105, 92, 108, 93, 109, 85, 113, 85, 92, 92, 93, 121, 105, 113, 108, 109, 117, 105, 108, 113, 117, 124, 121, 124]
def r2sG : List Nat := [12, 12, 13, 13, 20, 21, 21, 24, 25, 36, 37, 40, 41, 41, 49, 52, 53, 53, 56, 57, 57, 69, 73, 76, 76, 77, 77, 81, 81, 84, 84, 88, 89, 89, 97, 97, 100, 101, 101, 104, 104, 112, 116, 116, 120, 120]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [67333226499084]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 4
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc499016c5526e7ac4aee823c12718d3c
  | 6, 0 => 0xce189fc0c3e03a5073bf584e4aee823c328aca9e2813e420
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4444444444444444cccccccccccccccc0000000333333330000000033333333cc00cc00cc00cc00cc00cc00cc00cc033333333000000003333333300000000cccc0000cccc0000cccc0000cccc0003030303030303030303030303030303000cc00cc00cc00cc00cc00cc00cc00ce2222222222222220000000000000000
  | 0, 1 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0d1111111111111111111111111111111cccccccccccccccc00000000000000022222222222222222222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x743525352605435205432105
  | 6, 0, 0 => 0x352869643528964358b9604352054352a964352806
  | 7, 0, 0 => 0x4352896
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa44306367efc001eaa001f5e6df1f76feffffe155ffe0af92feaff07d6d71efaf9fff1920e08901016ef3e726040
  | 0, 1 => 0x4a3841418002910c1848a93ffffffc981016ef3e7b756c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe43867ffffc003ffe001ffc60e1f70e63fffc001ffe00f80fe07f07c0c7067a3867f39f1e08f19c006f1e600000
  | 0, 1 => 0xce3e6171e603f90e1848a93ffffff80000006f1e7b756c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

def isoMv_111 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_iso isoMv_111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (28, 12), (44, 12), (15, 13), (29, 13), (45, 13), (15, 14), (30, 14), (46, 14), (19, 17), (19, 18), (28, 20), (23, 21), (29, 21), (85, 21), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (27, 26), (30, 26), (35, 33), (35, 34), (44, 36), (39, 37), (45, 37), (39, 38), (46, 38), (44, 40), (43, 41), (45, 41), (105, 41), (43, 42), (46, 42), (51, 49), (113, 49), (51, 50), (60, 52), (55, 53), (61, 53), (117, 53), (55, 54), (62, 54), (60, 56), (59, 57), (61, 57), (121, 57), (59, 58), (62, 58), (67, 65), (67, 66), (71, 69), (85, 69), (71, 70), (75, 73), (105, 73), (75, 74), (92, 76), (108, 76), (79, 77), (93, 77), (109, 77), (79, 78), (94, 78), (110, 78), (83, 81), (85, 81), (113, 81), (83, 82), (85, 84), (92, 84), (87, 86), (94, 86), (92, 88), (91, 89), (93, 89), (121, 89), (91, 90), (94, 90), (99, 97), (105, 97), (113, 97), (99, 98), (108, 100), (103, 101), (109, 101), (117, 101), (103, 102), (110, 102), (105, 104), (108, 104), (107, 106), (110, 106), (113, 112), (115, 114), (117, 116), (124, 116), (119, 118), (126, 118), (121, 120), (124, 120), (123, 122), (126, 122)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 28, 44, 15, 29, 45, 15, 30, 46, 19, 19, 28, 23, 29, 85, 23, 30, 28, 27, 29, 27, 30, 35, 35, 44, 39, 45, 39, 46, 44, 43, 45, 105, 43, 46, 51, 113, 51, 60, 55, 61, 117, 55, 62, 60, 59, 61, 121, 59, 62, 67, 67, 71, 85, 71, 75, 105, 75, 92, 108, 79, 93, 109, 79, 94, 110, 83, 85, 113, 83, 85, 92, 87, 94, 92, 91, 93, 121, 91, 94, 99, 105, 113, 99, 108, 103, 109, 117, 103, 110, 105, 108, 107, 110, 113, 115, 117, 124, 119, 126, 121, 124, 123, 126]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 12, 12, 13, 13, 13, 14, 14, 14, 17, 18, 20, 21, 21, 21, 22, 22, 24, 25, 25, 26, 26, 33, 34, 36, 37, 37, 38, 38, 40, 41, 41, 41, 42, 42, 49, 49, 50, 52, 53, 53, 53, 54, 54, 56, 57, 57, 57, 58, 58, 65, 66, 69, 69, 70, 73, 73, 74, 76, 76, 77, 77, 77, 78, 78, 78, 81, 81, 81, 82, 84, 84, 86, 86, 88, 89, 89, 89, 90, 90, 97, 97, 97, 98, 100, 101, 101, 101, 102, 102, 104, 104, 106, 106, 112, 114, 116, 116, 118, 118, 120, 120, 122, 122]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [131354981368065]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 3
  | 6 => 115
  | 7 => 689
  | 8 => 535
  | 9 => 35
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd873d232a555595d127111ce
  | 6, 0 => 0x6d92537b6c90039168d1d82a68998a725e0cd01e5c3746f05bf2c2b05b72268c596b5f135967b07d591270ca57edda84571f203753d73e0b5124fc1f4e3085664e1c1fb64dff3aec4ceea8654cae1d9a4a722e714a219f0049bee43746530eee45f341804403c5e2415a01653e715c433b519c1d3a7f17023a7917c437e1ea7f3754e18a371141d83701c37133d05b8e33ae5d5632ebb3a42cc345d12c81572b2c0753bf2a92238f275e69d9273c7fb6270a3947255271eb2253cfeb218cbde71fbe02a51f73b4001eba24ca1d76cfc117f6bf5a15889732133958aa12779eb30fe769d60dfdc9e40cf95e9b05dfcaec0549102603986e7301b1e6520024ac97
  | 6, 1 => 0xf3dcbd42ec27516ee6c9c847ddada49cd89df8d0d568b451d20737bccf52259bceb5270acabd277ccab14746beb09457b96108cfaffda3f7adf01946acb0f175ab4a807daacc4de9a774d12fa5ab09709fdb4c299fd1dbfb9be4adfa9bccf3cf95e6e68c94bedf859368a16b90578eab8eef8eba8e6ad5a08cdb9e198b72df238ad60dbf89a495ae86de0e3186726bf1856fa39085391ab084e3517282def268826f9e95808fdd197f7c0de67cbf41307b77ab097ad369e279f5007775fcc60172cb39536f4596276dab9cf2
  | 7, 0 => 0xccebde90ca87f650c51f0e90c50b1400beeb3c30bcd89f40aa9374f0a6e173a0a43a2c80a35e04f0a15f3e709ec861709d1cbb00975d7d2093f65560911f18f08b20ca80891d3ec085814c60847990708397a7d07f6e68107c4f17b079cd42b0752c67506f20f9f06eb86ba06e6829306cb4f9006702c4b0630f1ee061fa53005d95f5205bed9d205b16ddb05af99e505a109890587632c0562d82e054720d705016f4504c24f6904bc7839045ad592041ba9de0403415803d1490503bff9d40307533202f6ee5302d6b59702c3a51a02986773027a56cc0220a7520203915201db182601c0a2e701a196cd0112a38100f7f11000e3454100ddacaa003debbf
  | 7, 1 => 0x1c1b4f211bf5e1041be5404a1be51b771bdf71631b86d9071b0b40491abab8251a8af6b41a7c3e521a64ce491a48036e1a2f70fa198e6699193520121931313f1923326719011df918a8fc4b1871f41e1827dd851811a86b1764a69c171fe5ec16db87d516bd0a59166030cc164c7bca16374ce615cbbab215580461155681451521965a15177f7b148ced4a146ac20b14239600141844ef137d159a130d36ff12e2719812cb213812af13aa1268587c12462bd4116463811129b4bb10ffd79210cdc72d10a883a9105323fc102d253b1023ca8f1019c3b40f0ee0ba0ed1cef50e8866b00e6fa2b50e150fb00def06a70d69f8b30d0c48db0cd661dd0cd582ae
  | 7, 2 => 0x2dcb302e2c8ff57a2c5edd722c381d072c017bf12becf9ce2bc41b672bbf38c12bb7946e2b6264c42b57f9062a994cca2a4ad19a2a1d15ee29e3487529cea10f292dc61e29018c1128e7344628c747de28ab0abf2763fe5f2763609f274327e3273c7fb626bde4b6265d76572631db792604191425b8ea7e254d36b02461f7992460eddc2435b990241b425323f4142323f2a7e323daaaca2355f3872354caa722b6e41b2294191922853e74227713f9224c113621af3d4421944118218ad0ea20d44a1520a3afea20306df02014f6c62003596b1f84e77c1f5c86281f3134971ed7b4ba1e99ebb21e38922b1d85e8be1d4ba48b1d3c2d0e1cb72e711c39af88
  | 7, 3 => 0x3fbb59973f66c3a93f6100963e4b1ee13dbcd7213da1925e3d6746f53d0fd5443cf995223ccac63d3cafc4243c763adf3bdd40a63bd347683bcb07e53b94d43b3b09ebd63a2d5f2439cd456f397ad20c395d73d239529d45390aed183902425a390150a338e82fc0386169bc383c32cb37ada190379768c23696f008368252be366f70bd360fe99035b46c5e356f47ae35001e8d34fd8f94347febe2347ab70e343ca60e33a2557d335a973e334724053315346132f7a62632a63d72328181fc3263c0e532420eb331715b2a316f021b30c1874830c0c03f3029ed1b2ffe65202fa90e352fa1bc442f2ce4cc2ea2529b2e8187b92e69e6642dd621082dcc7bfc
  | 7, 4 => 0x5194edea516bab825138b716506e1bf9501e93cc50146892500723c34f95f2914f746b474f4815b24f3dc68f4e6690584e520b5f4e3b135b4e1cfbd54ca055284c761c6b4b1fdc7a4b07b1ca4af02cde4ad628884ac5b9a74ab9876f4a09d7ab49eeeabe499df31d4982a83a48f4b38e48eba98648d1af4748a6f8554896ed0a487700a248471d16481e3e98471319634651ad3f45141c2044dd274c44a26673449cab7f446036eb441e1f6843c390384361a93f4345535f42e5da05428bfec142632043424d1e5142386eec422a4e42421dfd19415977994135385240f555e2407c88214062af3140383abf402ec04940219d5940106cb43fe87d793fbe8184
  | 7, 5 => 0x61b8fef3617bcd026152a0a96101f15c60b4ef9f6099207a603bb373601628c45fe8db155fd21e7d5fbe8aae5e21f32a5e0501665de068035db7513f5da43b845d81b6995d514b225d0653d95ce753795c8815965c81875f5bf3cfaa5be9bf4c5b73dee65b5bdba75b5b3ff85b12130b5af1f5905a8e698a5a659f515a56edbf5a25d2055a1db2ef59ff99ab59e7e5c259c7dc1a58d6503158bfd76757efe95c57acf5a35795859a5783654a577cac4657500c3f5719d895570e98ca56769f8f566cd1dc55eca32755a4455c554f9bc45547f4aa553f6c9a54ff35225497707f53e84be753e2c52953be1ef9533f520a531b31dc52eae2e952b0354c52313ac0
  | 7, 6 => 0x758df98c758401bd7570a549756cea1c7429fa14731dec59731c46387318b35072edbd66725cb801722e46e571f0a60171cd02fa70e28eb770b2b894708c04e0705a60a2703d20ac701736526f0d31046e295eb96e14d4ec6e13287e6db63f1a6d5aa46c6d53d52f6cf2899a6cd176506aac7db46a9fe50e6a6ccfd86a5e80fa6a33f91d6a1c89146a09e1ad69a23d036989bf9f695d1848691db11f68b22b4468afb55267fb20c567daed8f679e92206760805466b43935669afce2668cb624668c6516664bf56966028f3c65a3f96a65a1aa9e64e4a61b64cb04dd64c70bfb64b2fce36494b5b06437516063fc04fc62e9a1cf629bae85625f46916236c44d
  | 7, 7 => 0x8956a05b88dc4f82880cee86875cc5a787501d51873a8efc868e905285ad787d84edd7e784e01c0984b54a5f84a9e85f8496e31e848f9194847892e484554d61840328a083ee5eed83d55b4e83c1538f83c0d7478344802a82f22bd482649a2081f6410c81ba4da880b0623380a9df8880980f6f802d20f97feff27a7f7740317f620f797f480f877f0d5c5f7e36f1407dc0c5337d5f779a7d59eb577cfd474b7ce15ba57cc7490b7c0e26227bf0e1537b6994847b2d3ed67afae88b79e783ce79a807f87959983a795538f87907e91678d64f7c784384be7802883377911035777efa88771bb92a76ba1dcf75f9ddf475dbf21975d115c37595b23175904a58
  | 7, 8 => 0xa5ab0970a538cffca454e127a44f2b4aa4050625a38e262ca36c01e3a345b2d6a2dc495aa28a4511a1c4a1e3a1966a8aa17419bfa148dcdaa11191f4a0c6a2d09f15fc5a9ef5815a9ebf4db09e5a14da9e36c5729d8ab8f29d1992669cbca1149ca0039b9c9ef0b29bab27c59afd2b919a71029c9a5a1d339a552cae99a96ef69986726199835ea797ed280797d00e1e979656a2970f41a895c84254958b308f941cc5ee93ab894c93646bf091c827d09199fc1391945fd991853520911ab68b90faa97290f2d9f0901df0a69007f4cb8fe67b148fa3fecd8f9568fc8f0ae6b28e40b9f28da15e9c8d9ed34a8c6793118c384a368b5e6f088a39c5f98973e9a4
  | 7, 9 => 0xce2a00c4ce0d0bd6cde34b8dcdd53e1bcd787ffecd446402ccf20270cba89c1ecb77d926cb36b2a4cb214f4fcac62f30c945605bc8ccde9fc8a872edc8941f0fc89102e4c80901c9c7adb006c7239975c68757acc639282cc34128c4c3246cf4c1ef4465c18604b2becab730beaac655be749380bd816734bb3418a8baf17c84b9f7a2dbb92198a4b89a4bd5b7599c14b739b4d9b6b87180b5f12616b5a4d64fb4493837b3bc974bb3631aadb3615525b3121ee2b2789a5bb25f9167b25138d4b19336cdb1227ec1b10be9feafa095e0ae536968ae46bcf3ae322b3fac52b293ac31101aab392a54aafa63baaac1d3c5a9865f6fa89574a1a890d603a82e5aab
  | 7, 10 => 0xffd7375efc5978d2fb763187fb18ce24f9882daaf9359c4ef778a92bf3e928d1f3667e36f264f621f255e73af1910b3ef093d1feefb97255ecb0f16cec5ac6faea43a18ae9ed62b1e7dad2e7e7bab1f1e6fcdd80e6bb62a5e53031e4e3f062c0e38016cedeea97d0debad3e1de97ca1fde5621b6de2a1898dd568e15dc3351e5db245402db20a56cda853ce9da28eb7dd8c02ba6d72631afd722c14ed6b729b2d5c28945d59a69e7d59032fad4f474f5d43ff8f9d2a0df49d144a0a0cfb82fdbce4fd9a5
  | 8, 0 => 0x127e0843120d0f3e1203cd3d12034bf411f2fca411aa665d1134d98b10fb98ac10cf47f7100673930fd78a7a0fc3b1df0f0eb80d0f06994d0ebf39420e0815b50d82bce40d552f9b0d4abfac0d3268a60c773f860c5d09e50c51f0e90b0609310aefa66c0ab35a530a7b81a90a79ceff0a6e173a0a1fa6d609de22d109d68ccf09c00ece08f35af20835500807db97c807c4f17b078c2302072f7f9a069910f8066678db064e1a2f0630f1ee05dedabf053879fc050fba7704dcbd2404c0635403b7b653039fa6b50335e21d02dfb56302c61e3b029f3d030262d4770164f91b012c952500e490f200e34df100ddf2a300cfb35b0028e6e600274461002734cd
  | 8, 1 => 0x23c8f7f1234f5f792301d1c922a83ace224ab55921eb7d35213adaef211ed87820d53b2f20d44a152073dbac1f598dcd1f233dd11e57e5a11dedaf2f1de7d8d11d6cc1251d4ba48b1d29cf891cf51ab41cca14431cb620801c4397801bfa5e071b87837d1b7a5e6c1b3c53961b23c1681a97e4a01a8a871e1a7c3e521a69146e1a64ce491a23b7671a1f54ee1a05425419adf713194af0fa19056fde18f6971718d249fc17beeb92179e925317200d3a16d17ef2168f19c1166637bb15ecdf7b15d5932115c9f8f414e4c638146bfc301464369913f2b34813e03d4013b9b299137f559c13753dcd13172ba712f6841612d340b412afea60128e6dbe128c14af
  | 8, 2 => 0x3758d8c136c21e2336c157f03674907336703f89360b263135758c3a353ad8eb351f28e734fd8f94340a2dc333eafd3e33c6600132f7a62632a51194326090e23255c9aa321af59831caa44b316461b030f8a76830f503c13029ed1b2fb62c572ee480802ecb0af82eaf12402e8161812e5ad0f42e1d54c32de250752dbc729b2c59084e2c54b4db2c07c3d52b7606152b61d0852adb030f2a92cbe42a8c93c12a6313172a4383fa2a2fc9032a23fcd82a134ad929cf964b29cf5f9a29c14690298a64c928e43b1e281f5435279654aa277001772763fe5f27561ea9263c19f42629e4ba2603f20d25b8ea7e25050bbd24ebbc0224b5eed524582c842406283b
  | 8, 3 => 0x4999d4f84982a83a4917934748dc8e64488128734827f46a48262bfc47af64b847aa86504795521e4747e7a8466ebc01462e36a1460f732745e81771455463f44553225e455186bb454ab35b451c491b44fa1db344bce07c44a1f912431145a443007ac44291700b4273a13c426fb33d423158284210a9cf41f4466341dca50e416b83fa40fbaa5140c7e70740bb7374404f1c0b402ec049401c24793f6bf1183ef803273ed463d33ea9d6383e95daab3e8e344a3e70b6583dd5d1c13d5b38783d421e443c82caf53c1a0eb13bef7fd43b6409d33ae53f653ac240543ab903833a93fdb63a5d6d8d39dce9fb3958a0f3392c4c5d38b59803379bce51375cae67
  | 8, 4 => 0x645167ba632cf89862d211796256236e623d59bb61c4ca0961aab76f60de9ed7607f220d5fe8db155f0070025ec4e5225e7a70745e48a0085e46c38d5dfdfb1f5df314645d9313835cf92bd15ccd19515c99a7b05c83f2055c746d025c4f4d0e5be9bf4c5b104e755ad971495ab1743c5a659f515a3189ca58d9d41758afec955886daca586cdc5d5783654a56bc14ea55ef754355cccda3555817c95509264154faa4b65497707f547a381d53064a7252f4ce4052c7434051b693ab5169f3c250a5f51e506e1bf94fd860234fb656414f3dc68f4f23b3f54f0792e54ef8d9b44ea4dd984e2db7b74ddd2f934c976bcf4b8bd0864b7de2204b77e89b4a46c813
  | 8, 5 => 0x7e29b6107df89e587dc0c5337cd1c3137c6652a27bf0e1537be7163e7be224367b6994847b4f81ea7a915ed17a72d5957a0189a879eac4a4796de2c77761408c775fe21d76ce82737656ba3b76104223748f851c7433b9e773f2d57473effae7739aba4d72e473be724cc6ed70c409cc6ffad12e6fe72bac6fe334a96efb5b9c6e9f6f316ddf391b6dc9ac696db13d6a6d7021b16d5aa46c6ce1db266c9dac1a6c6fb5386c64739d6c3fb0cc6c2af9786c21c35c6bdfc9916bc50eb069a020e9698745fb68745794686b79bd6822534b67fd978d676cf9c5670c27f96633c4bb661c891c65a3f96a658d4dec6589e6d0657e3cb1653f8376650b7181646192be
  | 8, 6 => 0xa6132c8fa5b90342a4050625a22ad984a1227608a11191f4a02f27bea025d6c4a01ea3699fdffdca9fa8003b9e7fde839e6b37349e3da5289b2729919af4a61499f209fd9980045f99563c299953801d98a02c33988a940b9856c76d980b9786971b78fa9710f95096d0746a95f6170295beaa36936e5d7d91f1a28891bc48de913ca0a8904481bd8e0f31d78d9ed34a8d7d2b808cf9d90f8bf9ac1f8ad60dbf8acae67e8a59084f8a31c075890870db882cc929873a781286ca8c49869920c38679d8ee8655e2908610717384833e2e84554d6183f95bee83a757a58379858d82912c538245fc6c81825f1680bf2f298059a2527f3218677e66cd0b7e439ce0
  | 8, 7 => 0xd909a4cbd8a058a1d6f86189d6b3e76ed64c5e49d5785759d2ef6187d292fa8ed1bae1c4d0cad57cceb5270acd75390ecd3d5fe9cc72b8d1cb9ed109cb4cccc0cb0bf4d2cb0a7545cacc134fcaada87dcaa8a944c6a0e381c5e6d737c5abd254c4c3a943c423cc4ac1da9248c1c961a3c1a17268c01f313fbf203be4beaa9bedbe9151c1be46a967bd29a123bd248dbdbc61b383bb73ec4ebaf17c84b917cd8fb8c5c946b6b87180b5f3d32ab36f1e86b3294770b2eae545b1fbc708b1c03c6db1896bb8b137676fafb0ccd5af8570ebad3efc7bac857047ac0707d9aba72f48aaaa1b96aaa0bd87a9950cc8a923d7a4a854886da8249728a707e295a641cd3d
  | 8, 8 => 0xfe803dfafcfc83f7fb443382f89a850ff4d53b27f2721ab8f0c94cbfef602a22ea6b2033e955a311e54a75efe5439b84e1777f9ddffc3c88df995cf2df632782deea97d0dd836026dd2676c2dcdb46dbdbed6b78daa5403ed980a4da
  | 9, 0 => 0xf4ea3e47d292fa8ecd3d5fe9c56e85b2c2f82f95be137c31b398956ea11191f49983301d904481bd7be7163e7b9511f56bf3205363e0daa35c4f4d0e586cdc5d506e1bf94328eb013dd5d1c13d421e4436c21e2331caa44b2efa42272eaf12402a92cbe419d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaa8888888888888888ffffff00f0f00000ffffff00f0f00000f000f000f000f000f000f000f000f000ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffffffff00000000000000000000ffff0000ffff0000ffff0000ffff00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000ffffffff00000000ffffffffffffff00ffff0000ffffff00ffff0000fffffffff0f0f0f00000000000000000ffffffffffff0000ffffffffffff0000ffffccccccccccccffffcccccccccccc
  | 0, 2 => 0xffff0000ffff0000ffff0000ffffffffffff00000000f0f0f0f000000000ffffffff00000000ffffffff00000000fafa0000fafa0000fafa0000fafa000088888888888888888888888888888888aaaaaaaaaaaaaaaa0000000000000000ffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000
  | 0, 3 => 0xff00ff0000ff00ffff00ff0000ff00ff0ff00ff00ff00ff00ff00ff00ff00ff0fafafafa00000000fafafafa00000000f0f0f000f0f0f000f0f0f000f0f0f000ff00ff00ff00ff00f000f000f000f000f0f0f0f0f0f0f0f00000000000000000ffff0000f0f00000ffff0000f0f00000f0f0f0f000000000f0f0f0f000000000
  | 0, 4 => 0x55555555555555557777777777777777ffaaff00ffaaff00ff88ff00ff88ff00aaaaaa88aaaaaa888888888888888888fff0fff0fff0fff0fff0fff0fff0fff0ffffffff000000000000000000000000ffff0000ffff00000000000000000000ccccccccccccccccfffffffffffffffff0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0
  | 0, 5 => 0xf0f00000f0f00000f0f00000f0f00000ffffff00ffffff000000000000000000ddddddddddddddddffffffffffffffffaaaaaaaaa0a0a0a00000000000000000ff00ff00f000f000ff00ff00f000f000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5fafa0000fafa0000f8f80000f8f8000055aa55aa55aa55aa55aa55aa55aa55aa
  | 0, 6 => 0xfa00fa00fa00fa00fa00fa00fa00fa00fffffffff0f00000fffffffff0f00000cccccccccccccccc888888888888888800ff00ff00ff00ff00ff00ff00ff00ffff000000ff000000ff000000ff000000f0f0f0f0f0f00000f0f0f0f0f0f00000ffff0000ffff0000f0f00000f0f00000ffff0000ffff00000000ffff0000ffff
  | 0, 7 => 0xaaaaaaaa0000000088888888000000005555555555555555ffffffffffffffffaaaaaaaaaaaaaaaaa000a000a000a000aaaaaaaaaaaa8888888888888888888800ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ffa00fa00fa00fa00f800f800f800f800c8c8c8c8c8c8c8c88888888888888888
  | 0, 8 => 0xaaaaaaaa55555555aaaaaaaa55555555ffffff00ffffff00ffffff00ffffff00fafa0000fafa0000f0f00000f0f00000aaaaaaaaaaaa00000000000000000000f00ff00ff00ff00ff00ff00ff00ff00fddddddddddddddddddddddddddddddddffaaffaa00000000ffaaffaa00000000ffffffffaaaaaaaaffffffff88888888
  | 0, 9 => 0xffff0000ffff0000fcfc0000fcfc0000fafafafafafafafaf8f8f8f8f8f8f8f8a0a0a0a0a0a0a0a08080808080808080ff00ff0000000000ff00ff0000000000ffff0000ffff0000ff000000ff000000ffffffff00000000ff00ff0000000000ffffffffaaaaaaaaffffffff00000000aaaaaaaa000000000000000000000000
  | 0, 10 => 0xffffffffffffffffccccccccccccccccffaa0000ffaa0000ff880000ff880000f0f0f0f0f0f0f0f0f000f000f000f000ffffffff00000000f000f00000000000f0f0f000f0f00000f0f0f000f0f00000ffffff00ffff00000000000000000000fcfcccccfcfcccccfcfcccccfcfcccccffaa0000ffaa0000ffaa0000ffaa0000
  | 0, 11 => 0xfffffffff0f0f0f0fffffffff0f0f0f0ffaa0000ffaa0000ff000000ff000000cccccccc888888888888888888888888fa00fa00fa00fa00f000f000f000f000ffaaff00ffaaff00ff00ff00ff00ff00ffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaaa888a888a888a888
  | 0, 12 => 0xff00ff00ff00ff000000000000000000ff00ff00ff00ff0000ff00ff00ff00fffffff0f0fffff0f0fffff0f0fffff0f0fafafafafafafafaf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a00000000000000000faaafaaafaaafaaaf000f000f000f000faaafaaafaaafaaa0000000000000000ffff0000ffff0000f0000000f0000000
  | 0, 13 => 0xffffffffffffffff55005500550055008888888888888888aaaaaaaaaaaaaaaafffffffffffffffff0f0f0f0f0f0f0f033333333333333333333333333333333aaaaaaaaaaaa8888aaaaaaaaaaaa8888ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000fcfcfcfc000000005555555555555555aaaaaaaaaaaaaaaa
  | 0, 14 => 0xffffffffffffffffff00ff00ff00ff00aaaaaaaaaaaaaaaaaaaaaaaa000000000000000055555555ffffffffffffffff0000000000000000ffffffffffffffffff0fff0f00000000ff0fff0f00000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff000055555555555555555555555555555555
  | 0, 15 => 0xff0000ffff000000ff0000ffffffffffaaffffffaa00000000000000000f0f0f0f0f0fffff0f0f0f0f0f0fffffaaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8aaaaaaaaaaaaaaaaaaaa8888aaaa8888fafafafafafafafa0000000000000000ffff0f0fffff0f0f0000000000000000cccc8888cccc8888cccc8888cccc8888
  | 1, 0 => 0xffffff0000000000ffffff0000000000ffffffffffffffffddddddddddddddddffffffffffffffffaaaaaaaaaaaaaaaaffffaaaaffffaaaaffff0000ffff0000000000000000ffffffffffffffffffff33333333333333332222222222222222ffffffff00f000f0ffffffff00f000f0ffaaffaaffaaffaa0000000000000000
  | 1, 1 => 0xffffffffffffffff5555555555555555cccccccc88888888cccccccc88888888f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0fafaaaaafafaaaaa0000000000000000f0f0f0f0f0f0f000f0f0f0f0f0f0f000ffaaffaaffaaffaaff00ff00ff00ff00ffaaffaaffaaffaaaaaaaaaaaaaaaaaaafafafafafafafaf0000000000000000
  | 1, 2 => 0x505050505050505ffffffffffffffffaaaa0000aaaa0000aaaa0000aaaa00000f0f0f0f0f0f0f0fffffffffffffffffffffffffaaaaaaaa0000000000000000ffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaa00000000aaaaaaaa00000000ffffffffffffffffffffffff00000000ffffffffeeeeeeeecccccccccccccccc
  | 1, 3 => 0x2222222222222222222222222222222200000000000000000fff0fff0fff0fffffff0000ffff0000ffffffffffff0000ddccddccddccddccddccddccddccddccffffffccffffffccccccccccccccccccffaaffaaffaaffaaff88ff88ff88ff88ffffffffffffffff000000000000ffffaa00aa00aa00aa008800880088008800
  | 1, 4 => 0xaaaaaa00aaaaaa000000000000000000ffffaaaaaaaaaaaa0000000000000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffaaffaa00000000ff00ff0000000000ffaaffaaffaaffaaffaaffaaffaaffaaaa00aa00aa00aa00aa00aa00aa00aa00f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0
  | 1, 5 => 0xffffffffaaaa00000000000000000000fffffffffffff0f00000000000000000fffffffffffffffff000f000f000f000ffff0505ffff0505ffff0505ffff0505ffff5555ffff0000ffff5555ffff0000ffffaaaaffffaaaaffffaaaaffffaaaaf0f0f0f0f0f0f0f0f0f0f0f0f0f00000cc88cc88cc88cc88cc88cc88cc88cc88
  | 1, 6 => 0x50505050505050505050505050505050000000000000000aaaaaaaaaaaaaaaaf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ffffffffffffffffffffffffccccccccfffffffff0f0f0f0ffffffff00000000fafafafafafafafafafafafafafafafaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000000000000000fffffffff0f0f0f0
  | 1, 7 => 0xffff5555ffff5555ffff5555ffff555555550000555500005555000055550000aaaaaaaaaaaaaaaaffffffffffffffffccccccccddddddddccccccccddddddddffffaaaaffffaaaa00000000000000000f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ff0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0
  | 1, 8 => 0xffffffffffffffff1111111111111111ffffffffffffffffa000a000a000a000ffff0000ffff0000cccc0000cccc0000ffffffffffffffffffff0000ffff0000000000000000000000ff00ff00ff00ff00000000000000003333333333333333000000ff000000fffffffffffffffffffe00fe00fe00fe00fe00fe00fe00fe00
  | 1, 9 => 0xffffaa00ffffaa0000000000000000000000ffaa0000ffaa0000ffaa0000ffaa0fff0fff0fff0fff0000000000000000fa00fa00f000f000fa00fa00f000f000ffffffffffff0000cccccccccccc000000005555000055550000555500005555ffffffffff00ff00ffffffffff00ff00f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0
  | 1, 10 => 0xffffaaaaffffaaaaffff8888ffff888855555555555555550000000000000000fefefefefefefefe000000000000000000ff00ff0fff0fff00ff00ff0fff0fffff00ff00ff00ffffff00ff00ff00ffff0f0f0f0f0f0f00000f0f0f0f0f0f0000aaffaaffaaffaaff0000000000000000ff00fa00ff00fa00ff00fa00ff00fa00
  | 1, 11 => 0xffffffffffaaffaa0000000000000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaa0000aaaa00000000000000000000aaaaaa88aaaaaa88aaaaaa88aaaaaa88ffff0f00ffff0f00ffff0f00ffff0f0000ff00ff00ff00ff0fff0fff0fff0ffffff0fff0fff0fff00000000000000000ffff0000ffff0f0fffff0000ffff0f0f
  | 1, 12 => 0xffffffffffffffffffccffccffccffccff00ff00ff00ff00cc00cc00cc00cc00fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffffffffffffeeeeeeeeeeeeeeee0000fafa0000fafa0000fafa0000fafaaa88aa88aa88aa88aa88aa88aa88aa88aaaa0000aaaa0000888800008888000000000000000000005555555555555555
  | 1, 13 => 0xffffaaaaffffaaaaaaaaaaaa88888888aaaaaaaa88888888aaaa8888aaaa8888aaaa8888aaaa8888ffffffffffff0000ffffffff00000000ffaaff00ffaaff000000000000000000ff00ff00f0000000ff00ff00f0000000ff00ff00fc00fc00ff00ff00fc00fc00eeeeeeeeeeeeeeee0000000000000000
  | 1, 14 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c000000000000000002222222222222222ffffffffeeeeeeee0000000000000000cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd0fff0fff0fff0fff0fff0fff0fff0fffffffffffffffccccccccccccccccccccffffffffffffffff00000000ff00ff00ffff0055ffff0055ffff0055ffff0055
  | 1, 15 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af0f0f0f0f0f0f0f0f0f0f000f0f0f000ffffccccffffccccffffccccffffcccc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c55555555555555554444444444444444ff55ff55ff55ff55ff55ff55ff55ff5555005500550055005500550055005500fffff000fffff000fffff000fffff000
  | 2, 0 => 0xf0f0f0f0f0f0f0f0f000f000f000f000000ffff0000ffff0000ff000000ff00000000000000000000000000ffffffffa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8f0f0f0f0f0f0f0f0f0f0f0f000000000ffffffffccccccccffffffffccccccccffffffffaaaaaaaacccccccc88888888eeeeeeeeeeeeeeeecccccccccccccccc
  | 2, 1 => 0xffccffccffccffccffccffccffccffccfaf0faf0faf0faf0faf0faf0faf0faf0ffffffffff000000ffffffffff000000f0f0f000f0f0f000f000f000f000f000aaaaaaaaaaaa0000aaaaaaaaaaaa000000000f0f00000f0f00000f0f00000f0f0000000000000000ffaaffaaffaaffaa0f0f0f000f0f0f000f0f0f000f0f0f00
  | 2, 2 => 0xffff0000ffff0000ffffffffffffffff000000ff000000fff0f0f0f0f0f0f0f0f0f0f0f0f000f000fffafffafffafffa0000000000000000ff00ff00ff00ff00fc00fc00fc00fc00ffffffffffffffff0505050505050505333322223333222233332222333322220000ffff0000f0f00000ffff0000f0f0
  | 2, 3 => 0xffffffffffffaaaa0000000000000000cccccccccccccccceeeeeeeeeeeeeeee33223322332233223322332233223322ffffffccffffffcc0000000000000000afafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0afffffffff0f0f0f0ccccccccc0c0c0c0ffff0000ffff0000ffffffffffffffff
  | 2, 4 => 0xf0f0f0f000000000f0f0f0f11111111111111113333333333333333ffff0000ffff0000ffff0f0fffff0f0fddddddddddddddddccccccccccccccccffff0000ffff0000ffff00ffffff00fff0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffffffffffffffccccffffcccc
  | 2, 5 => 0xffffffffffffffff5555555500000000fafafafafafafafac8c8c8c8c8c8c8c800000000ffffffff00000000ff00ff00fffffffffff0fff00000000000000000ffff0000ff000000ffff0000ff000000fff0ff00fff0ff00fff0ff00fff0ff00ffffffffffffffff5050505050505050faaafaaafaaafaaafaaafaaafaaafaaa
  | 2, 6 => 0xddddddddccccccccddddddddccccccccccccccccccccccccddddddddddddddddfffcfffcfffcfffcfffcfffcfffcfffc55ff55ff55ff55ff55ff55ff55ff55fffffffffffffffffffcfcfcfcfcfcfcfcffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000ffeeffeeffeeffeecccccccccccccccc
  | 2, 7 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb000f000f000f000f000f000f000f000faaaaaaaaaaaaaaaaaa88aa88aa88aa88ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000fffffffffffffffff0c0f0c0f0c0f0c0aaaaaa00aaaaaa00aaaaaa00aaaaaa001111111111111111ffffffffffffffff
  | 2, 8 => 0xf000f000f000f000ffffffffffffffff8888888888888888cccccccccccccccc22222222222222220000000000000000f0fff0fff0f0f0f0f0fff0fff0f0f0f0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffffffffffffff0000555500005555fffffffffffffffffcccfcccfcccfcccff00ff00ff00aa00ff00ff00ff00aa00
  | 2, 9 => 0xffff000000000000fffff0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f50000000000000000ffffffffffff00000000000000000000eeeeeeeeeeeeeeeeffffffffffffcccc0000000000000000ff00ff00ff00ff00fa00fa00fa00fa00ffffff00ffffff00ff00ff00ff00ff00ffaaaaaaffaaaaaa0000000000000000
  | 2, 10 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeef0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a000003333000033330000333300003333fafafafaaaaaaaaafafafafaaaaaaaaaa000a000a000a000a000a000a000a00000aa00aa00aa00aa00aa00aa00aa00aaffffaa00ffffaa00ffffaa00ffffaa00
  | 2, 11 => 0xffff0000ffffffffffffeeeeeeeeffffffffeeeeeeee0000aaaa0000aaaa0000aaaa0000aaaaeeeecccceeeecccceeeecccceeeecccc0000ffff000000000000ffff00000000fcccfcccfcccfcccfcccfcccfcccfccce0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0eecceecceecceecceecceecceecceecc
  | 2, 12 => 0xff00ff00ff00ff00ffffffff0f0f0f0fffffffff0f0f0f0ff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0000000005555555500000000555555555f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5fffccffccffccffcc0000000000000000fafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffcc
  | 2, 13 => 0xffffffff00000000fffffffffffffffff5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaa0000000000000000ffffffff00000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffffffcccccccccccccccccccccccc
  | 2, 14 => 0xf000f000f000f000f000f000f000f00ffeeffeeffeeffeeffeeffeeffeeffeeffffccccffffcccc0000000000000000ff00ff00ff00ff00aa00aa00aa00aa00fff0fff0f0f0f0f0fff0fff0f0f0f0f0aaaaaaaaaaaaaaaaaa00aa00aa00aa0000000000000000000f0f0f0f0f0f0f0ffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 2, 15 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffffffffffffffffff000000000000f000f000f000f0000000000000000000ffffffffffccffccffffffffffccffcccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
  | 3, 0 => 0xffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff000000f0f00000f0f00000f0f00000f0f0ffffffffaa00aa00ffffffffaa00aa00fff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 3, 1 => 0xff00ff00ff00ffffffffffffffffff0303030303030303030303030303030300000000aaaaaaaa00000000aaaaaaaa00ff00ff0000000000ff00ff00000000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaff00f000ff00f000ff00f000ff00f000ffffffffff00ff000000000000000000ffffffffffffffffff000000ff000000
  | 3, 2 => 0xffffffffff00ff00ffffffff00000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaa0000ff000000ff000000ff000000ff000f0f0f0f0f0f0f0f0000000000000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a000000000ffffffff0000000000000000ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaa
  | 3, 3 => 0xffffffffffffff00ffffffffffffff00ffffffff00ff00ffffffffff00ff00ffffccffccffccffccccccccccccccccccffffff00ffffff00ffff0000ffff0000ffffaaaaffff0000ffffaaaaffff0000ffffffffff00ff00ff00ff00ff00ff00fafaf0f0fafaf0f0fafaf0f0fafaf0f0ffffffffffaaffaaffffffffffaaffaa
  | 3, 4 => 0xfffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffffff00ff00ff00ffffff00ff00ff0011111111111111111111111111111111ffffffffffffffffaa00aa00aa00aa00fafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaa00000000
  | 3, 5 => 0xfffafffafffafffafffafffafffafffa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x2c06020082941208038180aa040180802005
  | 6, 0, 0 => 0x8018040111889832100300802006108541c070301582a0e03880040560707c0c020080182a1903818040560a83804010f00181c070e818261260a8380e1c0984981c160d808021a60c81c30020082980e06010142e0c60701c0c160984982a070a01826126088400c020083d81c07010141a0c6
  | 6, 0, 1 => 0xa8201c070301581c1003008020a60a81c0c02008c182a2f01808022e60581c0c020082985a150701c0c0560a8380e06098b18322b0c008020060a8380e021500182a0714818040560a8380c021400182a0e03818042760a8384c060101582a07098342e1260a8380e060109582a0e1200c26126
  | 6, 0, 2 => 0x1f0541c070983582a0e038187a1360a8380e06010f182a0e15818040560a83876060100581c071d008020060381826170604982a0e1c818040560a8380e061c04981c0709834181260a8386e060101586c0e03818261260a8380c351a04982a330e008022e60a8380e320984980e1618808021a6
  | 6, 0, 3 => 0xc93006020080182a4b0306c040160701c9406010158920e03818264860701c0c022380186c4601808020060a8380c1b0101582a0703114261260a8380e060991182a1903818261260a8388602008018121103818040560a8380e062101587c150381826176071040e06010158800e03818043f6
  | 6, 0, 4 => 0x48200e062b80582a0725818040560a8386e060984982a5603818040560a83820060101581c072a950040160a81ca6020094982a0b03818040560884064020080182a1003008025260a8380c02138d182a0e039440c0560a9400e060101582a0727818040560a8380e4e01135808070300802006
  | 6, 0, 5 => 0x1f0541c070304d82a0e03818266160a8380c1b0984980e062a18004016048440e060984982a07030d42e1262f8380e180101582a072f018261260a8380e062e84982a0e03170261260a838b606098498b40703008020060a8380e060116582a0e03818040560a8380e060116182a0e010141a346
  | 6, 0, 6 => 0xa8384803010158be0e03860261260a81c0c021385d80e4b0305804016168541c070309d82a0e03818261260a838260d1a04981c4a2a808026761f0541c07030d582a0e03008026660a9940e2f0101582a0e03990266360701c94060984981c0601014680c60701c64020082982a0e03818c4136
  | 6, 0, 7 => 0x2a65038bc261260701cd2060101582a0e0381804686
  | 7, 0, 0 => 0xa8380e06009b05ce150701cf00106801c2a0e3b808020d33b8540e06010042e0f70a8380e063b04c00e750a8380e0601005ce815038500c0200b838e607010041a0070701836020083000e1539018040138801c2a0e03818047037b8541c0703008026e70a82c0e020083400e150701cda0136069c2a0e03818046b0038541c0703008d4127
  | 7, 0, 1 => 0xa8380e0600a0800e150701c0c0202889d020e0381804010038540e06010042e8070a81c0c02009fc00e150701c0c02009f9c2a0e03808027d0038541c0719004260070a8380e062b808f8e150701c0c01099e9c2a0e03818047b0038541c10010041a0070a81c0c57010142ee15038500c02009e9ce80e038182c0200b8541c070300802797
  | 7, 0, 2 => 0xa81c0c780085c00e153b81804010b99dc2a0e0381804890938541c070300802887438380e062b80802e150701c0c86011c1c2a0e038180485093855080e03818261270a81c62020083400e15070dc0c0200849c2a0725808020d0038541c0601004682e7418541c070300802e1507090060136001c2a0e0381804010538541c06008d468007
  | 7, 0, 3 => 0xa8380e062b808f6e930701c0c9209801c2a0e03808020d0038541c0703008e07a7488380e060084c46e150701c0c9001005c2a0e038191e703639d02a0e03818047070a8380e06471c000e1503804d80d0b801c2a10030080217003854a00746808020070a8380e060100518e150701d160200801c6c0e0381802130038541c8a0381826127
  | 7, 0, 4 => 0x1b0380e06011c000e1507018b80200849c2a0e0381804054c3a5c2a0e03818040170a838b6060100424e5f0701c300200829c1c070300802050638380e0109834180070a8380c02479c068e740a8380e1c01005c2a020083468170038541c0703258261274a8541c073680802e0e03818040106251c8c871981804010038541c0719008e0007
  | 7, 0, 5 => 0xa81cbc060100424e150728c0ca209801c0e060084c2e0c0038541ca101005400070a8380e0600a7c24e150701c0c0200a79d220e03818047011b9d13a1503818040170701c3a0601004f4e150701c0c9c38001c2a0e03819360200b8541c0746808028070a83856060100424e15072680e0601015c2a0e0381804014cb9d01c070e81804017
  | 7, 0, 6 => 0xa8640e030100400e15230cc040106801cbe150701c0c0202b854100e03818ae0170a9400e065400400e150701c0c0200a9dc2a0e03818260d0938541c070300802a671b0380e180100400e0e2081c0c0200849c1c07011c01a0c0038540e1403294020070701d48060100424e150701c847006801d22150701c0c13093904a0070300802007
  | 7, 0, 7 => 0x381804700b83000e5f0386004010b801ce8150701c0c011ab9400e0601004180070a8380e06010142ee150381884700b801c420e0381804010638380e0601014180070a8380e06010055ce150701c0cad01005c2a0e1b8180401003855580703008020070aaac0e06011c000e150701c0ca800849c2aaa038092c0d0038541c075480802007
  | 7, 0, 8 => 0x3a0541c060100468e150701c0ca800a01c1c071900802920039d02a0e1200c04017598380e060100446e150701d640258849c2a0e038c8026c00397c160703008020070a8380e06009b0f4e150701c0ca538001c2a0e03ab4aa0200b824220703008021270701c0c020083024eb00a8380e0601005c2a0e0381884010938541c070300802af7
  | 7, 0, 9 => 0x701c0c020083100e150c81c0c0109801c2a0e0317004010038541c075a808020075a0541c07030080ae740a81c04010685dc2a0e45018040133b8d81c0703004d80070a8380c02008d0f4e5f070400c0200801c1c070306004010538541c370315c04017000541c06098d024c090881c0c020083dc2a0e03818040130b8541c060d80802127
  | 7, 0, 10 => 0xa8380e063100802e09088400c0200801c1c07009b01a0c003838200601004180070a8380e0200ae800e3e0a8380e0601005c1c07031e0020c003838ee060100418677000541c07030084ec930701c0c9236001d72150701d700200b8541c07010051e0d7488380e06009b046e15070ac0c0200801c2a0e0380962b70038541c07010056c0d7
  | 7, 0, 11 => 0xa83856062b80802ec10a8380e0601005c2a0e6001804010038541c0726018040570a81c640200a5800e150381804014785dc2a1903818047000381c0c3101004180070aafc0e06012f800ebd0a8380e06012d9c0e4b03008020c0038541c07032f0020070a8380c13380d000e150381804015b05dd220e03008023411b8541c07010041abb7
  | 7, 0, 12 => 0xa8380e06010058ce0e2081c0c5701005c2a0e0381804c502b855880e03818040570a8380c0200b0ccee150701c060200829c2a0e0381884010038540c310d808020070a8380e6401004c6e5f070ac300200801c2a0e51819446c00381c0c013605c180070a8380e010983424e0e039280c0200849c42150701c0c016138541c110381826127
  | 7, 0, 13 => 0x3a0541c070323802e150701c047006849c2a0e039b40c0202b8541c0703009960170a8380ca5008d000e1507018360200801c2a07030092cca0038380e5501004180070a81c0c010985c24ec907130040106801c2a0e03b2004010038002a0e038080a0d60ab100c02008d044e150701d640258801c2a0e03818040163b81804011a05c18007
  | 7, 0, 14 => 0xa8380eb22b80962e150701c260d00049c2a0e03818040167b8541c071981804057649300c020085c00e1503818040167001c121103818ae0200b8002a07030080a1763a0541c071900802e15070900e0601015c1c7725018040133b8541c0703108ae0170a81c0cad3000802e150701c0c0200b35c2aaa0701c0c130938541ccc0300802007
  | 7, 0, 15 => 0x481c0c020088c44e150734c0c0200801c6c0e038c80401003854320703004d80070a8380e0200b4800eaa03818049606001c2a0e038190a130938541c060d95c040173a0d81c070300802e150701c0c0251015c2a0e03008023468b81c944b03008020070a839a0060100400e150701c0c0109829c2a0703008e017093854a0070300802127
  | 7, 1, 0 => 0xa8380e0200b081ae156c01c0c0200801c2ad70701c0c0202b854320601004680070a8380e060123dace870701c380200801c2a070a008020d0038541c070300802d570a8380c0200b5000e74498380e0601249d260e038191c920038541c0703008029470a838ee070304c24e740a8380e06099c1c2a070304c2e000938548c100300802007
  | 7, 1, 1 => 0xa83820060100424e740381804010b831c2a070300802c20bb8541c07031e0021270a81c966d0300802e150581c0c0200849c2a0e03819bc130038541c070304c24dd70a8380e060137000e1507018e06c1a001c2adb03808020d0038541c0601005b40070a8380e06011c014e150700c040100365c1c070b008020d0039d01c07010041a0c7
  | 7, 1, 2 => 0xa8380401068d024e3e0a8380e06012d9c2a072581804010938541c8d01005440070a8380e0601015c2e740a8380e0652805c1c1003008020011b8541c0703108028f70701c94062b80802e150701c0c1311049c2a0e03808e00d003af42a0e03818260070a8380e060138024e740a839460601289c2a0e0381804016fb8541c07009b01a127
  | 7, 1, 3 => 0xa8380e57011c01ae150392c0c020088dc2a0e03819c80202b8541c0703008021270a8380e065680426e0e03874040106801c2a0e1b8180213003a1c1c0703008022e70a8380e6d2a80802e150a0dc0c0200801c2a0703008e0170038540e0601005c60070a81c0c013605c24e0e038180401062edc2a0e5181804e20038541c1003008020f7
  | 7, 1, 4 => 0xa8380e06428d424eec0701c0c020088dc2a0e03818060202b8541c070300802eb71b039d4060100400e3e0a8380e0609849c2a7725818040133b8541c0703008020f70a81c9e062b80802e15073a40c0200801d0e0e0300802340038540e1c010042e0070a8380e0200835d0e150739c0c0273005c2a0e7280c04010038540c02008d02e127
  | 7, 1, 5 => 0x3a0541c07031c0d8e150701c0c0277049c2aaa0381804ed0038541c0703108e01270a8380c02008d014e150381804010bba1c2a0e03818040533b9d02a1903818040170a8380e0656808e0e15070dc0c0238001c2a0e0381804014038541c0703214d81270a81c0c57011c02ee152801c0c5701005c120e0381804010539d02a0e0300426347
  | 7, 1, 6 => 0xa838480200bcc00e155501c0c024b049c7c150701c0c0109b8541c07033c8040172f8541c070304c24e0e038180401063c5c2af00381804010038541c1003008020070abbc1c070300802e150701804851a049c2a0e1581802130038541c0728818ae0170a82c0e0601004a4e150701caa020088dc2a0e3b818040133b97c1c070c00802127
  | 7, 1, 7 => 0xabe00e2f0100400e150381804010b8b9c2a0e0381804f702b8541c0729808020070a81c0c011a85c00e150581c0c5701005c2a0e0381804017b38541c070300802f570a8380401068d000e0e2081c0c0109801c2a0e0381826170938541c772a808026773a0541c06011c068e150701c0c1300359d92150701c0c0202b8541c07033d002007
  | 7, 1, 8 => 0xa8380e017e03400e150701c0c0200949c2a0e0381804fb0038540c02008d02e007038500c020083000e151200c04010b801d26150701c0c0202b8541c07031c13e0070a839f406013e400e3e0a8380e06011c1c2a0e0381804051a38541c100315c040170a8385606011c000e15070195a020099dc5a150701c0c0200b8540e4b2a80802007
  | 7, 1, 9 => 0xa8380e0656804d8e15070dc0c0136001e040e038c804010038541c070300a020170a8380e0680008e0e150392c0c020099dc2a07030091e700bb8f82a0e03818260070a8380e0200bfc00e150715c0401068d1c2a075905004b10038541c077f00802007071040e06011c000e157e81c640200801c12110381802130038540e4b0315c04017
  | 7, 1, 10 => 0xa8380e0200c2000e150701c040183801c2a0e039300c130938540e06010060c007048440e06011c000e150701c0c57013edc2a0e032b404011a38540c5701004681770a8380e06211c000e15070915a0301005c1c0703008030511b85508070300802dd71b3f40e060100400e1507018360109801c2a0e0381805040938380e068180802237
  | 7, 1, 11 => 0x8683898060100400e150701d1c0106801c2a0e15818026c0038541c0703108ae7070a8380e06012d824e150701e180200801c2a0e0381a16130038540e2f01006140070a83a12070300802e150723404011a001c2a0e0306c04700038380e1c01004180070aa100e060100444e0e03008023406049cbe0e2600c04010039d02a0e03004d8347
  | 7, 1, 12 => 0xa83a26060100400e150701c0c0200c49c2a0e0381803110038540e0601006200070aaa80e062b8092ce150743d1a0200801c2a0e03818f0015db8541c07010041a7a70701c94060084c00e3e0a8380e06009b1c1c075907404b10038541c07030091e1272f8380e182b80802e150701c0c0109a51c2a65038bc04010938541d0e0180802007
  | 7, 1, 13 => 0xa8380e0601014e0e150701c0c0200c59c1c072501804700038541c078a808020070a8380e06010051ee150701c0c0238251c2a0e038cc0c130938541c070300803147000540e060985c24c15070900e0609849c6c0e03808020d0038541c070300802b673a0540e06010042ee1507018029f1a001c7c150701804011a3838820703004d8007
  | 7, 1, 14 => 0xa8380e060100638e150701c0c0202b09c2a0e0380a371a0039d02a0e1b818040170a8380c42008d000e150701d640601015c2a0e03818051900bc602b1703818040170a8380e6d013dc02e150744c0c5701005c121103818026c0038541c0703288261270a8380ca8008d000e0e038180401060b9c2a0e0340004011a3a4c1c07012481a007
  | 7, 1, 15 => 0xa8380e069200400e159181c0c0200801c2a0e03c8804010038541c0790808020070ac800e060131402e150701c0c42479c1c2a0e5900962340038541c0703008031f70a8380e068f00802e150381826700b801c2a0e0306c026c003854a00703004260070a8380e0600c7400e090881804011a001d220703008021711b8380c02008d018007
  | 7, 2, 0 => 0x701c300200c9c00e740a8380e0600a7dc2a0e0381804019338541c7703004266770a8380e06009b128e150701c0c0200bc5c2a070329402170038540e0617808022e70aaa80e060125976e155181804a20b801c2a0e0381804700938380c5701004680c70a9400e06011c000e210a8380e06011c1c2a0e03818021307b8564a070300802007
  | 7, 2, 1 => 0x3a0541c070310802e150701c0c0309849c2a0e1b8194a01003824100703008020070a838ee06011c0cee150701c0c8621005c2a0e0300802051a38541c0109834680070a81c96060084c00e0e959300c0200801c2a0e9500c04010038541c0703008e00f70a8380e060100652e0e039280c0136001c2a0e9401804a2003854ca071795c04017
  | 7, 2, 2 => 0xa8380e06008d424e1503818e06c0b801c2a5003818026c0039d02a0e0306c040170a8380eb2012c4f4e1505818060200801c2a0e011c01a340038541c070300a5c0170701c0c0200cb400e150701c0c1333849c2a072581804700038541c0794018260070a83836020080034e150728d1a0251001ce8090881c0c0200b8541c0703008032c7
  | 7, 2, 3 => 0xf82a0e0381826c150701e660601015c2b320380803310038541c0703004d80f70a8380c02008d024e150701c0d3001005cbe0e0386002130038541c240180802127048541c07030080ae150701c0c0249015c42150701804011a3b242a0e03818261270a8380c02028d000e150701c0c130918dc2a0e0381804700038541c0703008e12f7
  | 7, 2, 4 => 0xa8380e0600ad826e15074d4060200801ce8150381802130bb8541c0136034680074381c0c020085c00e0e038194a0106001c2a0725818026c003839460601288180070a8380e0200834f2e740701c940601005cbe0e0386004700038541c07030d4001270a8380c570101468e150728c0ca851001c2a0e5181805340038541c0601004680f7
  | 7, 2, 5 => 0x701802131a03000e150701c0c025b1c1ce8150381804700bb8541c070300a7a0073a0541c07030080ae1507090060200801c2a07030090a170938541c0601006793b70a8380e069d00802e150701c0d3909801c2a0e03818021347bce02a0e03818040170a8380e069b9c000e15030c404011a001c2a0e0381a6c01003af4e8150701c0c137
  | 7, 2, 6 => 0xa8dc0c020085c00e15070ac0c0200829c2a0e080c804010038541c0759018261270a8380e06921c000e153281c5e0238001c2a0e0381826700938541c070300a7e0070a838060200cf800e0e03008e03406001c2a0e1200cae0200b854ca0717804260070701c64020080046e5f0701c300136001c2a0e2a80802340038541c07030091e707
  | 7, 2, 7 => 0xa83856020083400e150701c0c0200d09c2a0e03d040c0200b8541d4003008020070a8380e0600a3cd8e0e039a40c5701005c2a074680802170038541c07030056c6c70381804010b83024e150701c0c57014fdce81503818026c0bb8541c0703218040173a0541c020083468e19039300c0200801c2a07032b404010bb8541c07030080a277
  | 7, 2, 8 => 0xa8640e060100424e150381a00020085dc2a0e03818029fa2b854ca0717804d80073a17c1c070c00802e150701c0c0238309ce8150701c0c423838540e0600a7c2e0070a8380e064e00400e3e0a81c0c020085dc2a0e0300802345db8541c070321884707071040e020083400e150751004011a001c2a0e0381804011eb8541c030100686007
  | 7, 2, 9 => 0xa8382207030080ae150701c0c02383a1c00150701c0c3509301c0c57010042e0c7048541c070304c24e15075280c0200801c2a0ea4818040133b8541c0703008034870381804010b83000e3e0a8380e0601215c2a0e03818040113b8540e06210042e007a38541c070300802e150701c0c7036049ce8150701c0d4600b8541c070300802447
  | 7, 2, 10 => 0x881c0c0200d3c00e150701e9c0200801ce8150701c0c130938541c07030090a0570a8380e06014fd84e152801c040106801c2a0e1200c0470003d342a0e03818040173a054ca071780802e150701c0c570109dc2a0e0381a980200b8541c070304d1e7070a8380e061a9c000e150701c0c0200d2dc2a0e1200c02130038541c07030084e007
  | 7, 2, 11 => 0x842a0e03818ae017
  | 8, 0, 0 => 0xa8380e06aa80802008648380e0601004180080a8380e060100400948001d02a0e03818021370a8380e0601006a8008810541c0703008e00080a8380e0601005441280aaa81c0703004260080a8380f5303008020080a8380e0601006a40080a8380e0601006a20080a8380e02009c01a0080ad401c0703008020080a838220703008e00080a8380c0200834680080021c1c070300802007
  | 8, 0, 1 => 0xa81cda0618808020080aaa81c0703008e00080a8380e0642804260080a8380e062a80802008000541c07030090a1270a8380e06ac00802008000541c06009b0680070a81c0c02009c02e0080a8380e0601004461280a9180e061780802008000541c0703008020a70a8380e06ab808020080a8380e06010040a0085a0541c070315c040180a8380e06ab00802e880a8380eb2010041a008
  | 8, 0, 2 => 0xa8380e060146c020080a8380e4c0315c040180a8380e062b808020580a8380e06ae008020083a0541c0703008029680a83a6a070300802008000541c07010041a0070a81c0c020085eb60080a838ee070300426008498380e0601004180080a81d6406010042e0080ab101c070300802008001d02a0e03818047070701c0c02008d0180080a8380f5a03008020080a8380e06ac80802008
  | 8, 0, 3 => 0xa838ee0703008e0008000540e06010042e0070a8380e0200834001a80ad801c0703008020080a838480703008020080a8380d560100468008108541c070300802008648380e4c03008020080a8380e0601006be0080743c0e060100418008af0541c0703008020080a8380e0601214e00080a81c0c020085eba0080a8380e0617808021280a8380e6d03008020082f8380e060c00802008
  | 8, 0, 4 => 0xa8380e0601005440080a8380e0601004016280a8380e06010064e0080a8380e060084c00228000541c072b808020d7048540e0601004002283a2442a0e03818040180a8380e0601005c00080a8380f6103008020080a8380e0601004001280a8394607010041a00804855fa0703008020080a839643703008020080a838220703004d80080a8380e062b8098a0180ab101c070315c04018
  | 8, 0, 5 => 0x541c370300802007498541c070300802948000540e062b808021770a83848070315c040180a8380e0601006c80080a8380ea10300802008810541c0601004680080a8380e062b8080a0080aa8c0e06010042e0080a81c0c020085c001a80a8380e0601004000f80a9181c0703008021280a8380e6d0315c040180a838220601004680080a8380e0601006c60083a0541c0703008020d8
  | 8, 0, 6 => 0xa838ee060100400678000380e0601004181270a8380e06010067c008001d02a0e03818026c70a8380e06011c000d680a8380f2803008020082f8541c0701808020080a8380e06011c0002280a8380e062b808021280aaa81c0703004d80080a8380e0601808021280a8380e06b2808020080a8380e330315c040180a8380e060100400808000541c07032b404017328380e060100418008
  | 8, 0, 7 => 0xa8380e060100678008648541c0703008021280a8380e0601004246380a8380e06b4808020080a8380e0642804d80080a8380e062b808022380a8380e06428046a008868541c0703008020085c8541c070300802008001d02a0e03008023470a8380e06b4008020080aaa81c0601004680080a8380f6703008020080a8380e0601004ce128b30541c07010041a0080a8380e062b80802a28
  | 8, 0, 8 => 0xa8380e0601006860080a838ee0601004680080aaa80e06010052c008000541c07030053e0073a0541c070355804018000f82a0e03818040172f8541c0703004260080abe01c0703008020080a8380c0242804680083a056d40e0381804018000541c2b03008020070a838ee0703004d80080a8380e0601005dc0080a8380e0621004e0008048541c07010041a0080a8380e0200a481a008
  | 8, 0, 9 => 0x541c0703400040173a0541c1103818040180a83ada0703008020080adb01c0703008020088c1d02a0e03818040180adac1c0703008020080a9181c0703008020080a8380e060084c2e008498541c0703008021280a8380e0672008020080003882070300802007760541c070300802008048540e06010042e0080a8201c0703008020080a8380e0601004681280a81c0c0200a482e008
  | 8, 0, 10 => 0xa8380e067215c040180a8380e06011c02e0080a8380e0601004006780abf41c06010046800800024220703008020070728c82070300802008000541c0703108020070a83a1e0703008021282f8541c0703008e00083a4082a0e03818040180a8380e0601808020080a8380e06009b0002280a8380f70010041a0080a83898330300802008b78541c0703008020080a8380f6e03008e0008
  | 8, 0, 11 => 0xa8380e0601006e2008648541c0703008020080a8380e060195c040180a8380e0601004006380701c0c0200830001a83a0541c07032e0040180a8380e0601006720080a8380e0601006080083a055540e0381804018000541c060d808020075e9d02a0e03818040180a8380e060c008021280a8394607032a002008000541c0759009620070a9181c070315c040180a8380c02008d000228
  | 8, 0, 12 => 0xa8380e0601004680080a838480701808020080a8380e0601006ee0083a0541c07030090a0180a82c1c0703008020080a8380e4c03004260080a83aec0703008020080a8380e0601004017580a8380e0200ac41a0080a8380e06013dc020080a8380e062b808026780a8380e0601006e80080a83ae60703008020083a0541c07010041a0080a8380e0601006140080a8380e0601006e4008
  | 8, 0, 13 => 0x2f8541c0703004d80080a8380f7b010041a0080a8380e06010051e008bd0541c0703008020080a81c0c0200ac42e008000541c0703008029470ab101c0703004260080a83af20703008020080a8380e06010056c008648541c070315c040183a0541c7703818040180a8380e0681808020080a8380e0601004013b83a0540e06010042e008498541c0703008020080a8380e06bc00802008
  | 8, 0, 14 => 0x701cda060b008020080a8380e060e008020082f8541c0601004680080a8380f8003008020080a8380e0601004e01280a8380e0601006fe0080a8380e06009b02e0080a83afc0703008020080a8380e0601004017d80497c1c0703008020080a8380e4c03008e00080a8380e062b809ee018000541c070300802057be0541c070300802008000541c070084c1a007000380e4a0300802007
  | 8, 0, 15 => 0xa8380e062100802008000541c07011c01a0070a8380e060084c001280a8380eb203008021280a8380c02008d02e0080a8380e3303004260083a0541c070300802228000540e060084c2e0070ab101c0703008e00080a838480703004260080a8380e06010069e008c18541c0703008020080a83b040703008020080a8380f810300802008498541c070315c040180a8380e062b80802348
  | 8, 1, 0 => 0xa8380e06011c000128000541c070300802127c30541c0703008020080a8380e3303008e0008000540e06011c02e0070a838480703008e000800054a0070300802007c28541c0703008020080a8380e06010056e008000842a0e0381804017000541c07030080a0070a81c0c020085f080080a8380e0200a581a0080a8380c02008d0180080a8380e0600a88260080a83898060180802008
  | 8, 1, 1 => 0x54160703008020070a8380e0601004e0008000541c0703008028070a8380e060100401898000541c070315c040570aa8ca00703008020080a8380f8803008020080a8380e0601004244880a8380e4c03004d8008000541c0703008020f70a8380c02008d2a20080a8380e0601288e0008488541c07010041a0080701ee00601004180080a8380f8703008020080a8380e6d03008021a8
  | 8, 1, 2 => 0xa8380e06010071c0080a8380e06010071a0080a8380e0601005840080a8380c02008d3180080ae2c1c0703008020080a8380e0601004461a8248541c0703008021280a8380eb20300802008000541c1003008020073a17c2a0e03818040180a8380c0301005440080a8380f8a0300802008000541c7703008026770ab101c0703004d80080a83898060100468008488540e06010042e008
  | 8, 1, 3 => 0xa8380e0601804260080a8380e06009b0001280abf5540703008020080a838da0601004680080a8380e3303004d8008000540e06009b02e0070a838480703004d8008c88541c0703008020080a8380e062b80802708000541c0200834680070701c0c0200ac418008c80541c070300802008000540e4b03008020070a839460703008028083a0541c070300802178c78541c070300802008
  | 8, 1, 4 => 0xa8380e020083401948048541c0703008021280acc81c07010041a0080a8380e0601005241280a8380e06c9808020080a8380e060084c006780a8380c02008d0001280701c0c0200830019280a83866060100468008000540c02008d02e0070a8380e0600a88d80080a838480601004680080a9c81c0703008020080a839460703009440080a8380e062b80802c280a8380eb20315c04018
  | 8, 1, 5 => 0x3a0541c072601804018cb8541c0703008020080017c1c070c008020070a8380e060100400e880a8380c02008d000238000541c0703108e00070a83942060100468008048541c0703008020f80a8380e510300802008648541c0703004260080a81c0d56010042e0080a8380e062b808e00080a83b2c0703008020080a8380e0601808e00080a9181c070e008020080a81c0c020085f2a008
  | 8, 1, 6 => 0xa8380c0200cf0680080a8380c0301004006780a8380e0601004002e80a8380c2f01004680080aafc1c0703008020080aaa81c07010041a008648541c0703008e0008048541c100300802008810540e06010042e0080a8380e060084c680080a8380e06010051e708000555407030092c0070a839f4070300802008248541c0703008020080a8380e0619008020080a8380e06011c000678
  | 8, 1, 7 => 0xa9181c0601004680080a8380e060123ce0008000541c0703008028f73a0541c0703008021282f85432070300802008000541c070300802b67048541c0703008020083a0541c071981804018001d02a0703008021773a0541c240381804018109d02a0e03818040180a8380e06011c0680080a9181c0703008022e8cc0541c0703008020080701c0c020083418008488380e060100418008
  | 8, 1, 8 => 0x648541c0703004d80080a8380f330315c04018000541c0703004261270a8380f990300802008000380c02008d018007048541c070315c040180a8380e062b808029280a9dc0e06010042e0080a8380c5701004680080a8380c0301004680080a8380e06009b0006780a81c0c02428042e0080a83a1e0703008e00083a0541c070300802a280a8380e0601804d80080a8380f330300802008
  | 8, 1, 9 => 0xae701c0703008020083a0541c0703008020080a8380e060084ce0008000541c0703008e01270ae6c1c0703008020080a8380e06009b0680080abf40e06010042e008000002a0e03818040560a83914070300802128648541c0601004680085c9d02a0e038180401800054ca0717808020070a83a1e0601808020080a83b340703008020080a8380e0621008e00080ac801c070300802008
  | 8, 1, 10 => 0x541c070300802c270a8380eb203008e00080a8380e060100401928488380e060100400238550380e0601004180080a8380e06bd808020083a0541c070315c040183a0541c070300c04018cf8541c070300802008488541c0703008021280a83946060100544008cf0541c0703008020080a8380e0601005f20080a8380e06ce808020080a8380eb20300426008000541c070304c00127
  | 8, 1, 11 => 0xa81c0c020085c180080a8380e060100740008000541c060100468127071dc0e0601004180080a9941c060100468008000541c0703008e00070a8380e370300802008000541c0703004d81273a3242a0e03818040182f8540e06010042e008810380e4c03008020080a8380e060100400d980a8380e0601007080080a839140703008020083a0541c0703008026780a8380c180100468008
  | 8, 1, 12 => 0x48541c0703004260080a8380e0600a48260080a8380e0601007460080a838220703008021280a8380e0601007440083a0541d0f03818040180a8380eb203004d80080701c0c020083000228000541c070300802e870a8380e06ab008021280abf40e330300802008000541c070315c047073a0541c070300802b680a8380e06009c0d8008498541c0703238020080a8380e060168402008
  | 8, 1, 13 => 0x2f8380e0601004180080a8380e0200a881a0080a8380c02008d0001a80a838ee0736818040180a8380c02008d0e20080a8380e06010072a008000541c07030091e707048541c0703008e00080a8380e0601248e0008000541c2401808020070a8380e028d8041a0080a81c9806010042e0080ae901c0703008020080ab101c07010041a008810541c0703008021280aafc1c0703008e0008
  | 8, 1, 14 => 0xa8380e06011a8020080a83822070315c040180a8380e0601214001285e8541c0703008020080a83b4e0703008020080a8380e6d03008022283a0541c0703004260083a0541c075901804018d30541c0703008020080a83a1ea303008020080a838ee0703008021283a0541c0703008027080a81c0c020085c001280a8900e06010042e0080a8380e0601214021280a8380e06010074a008
  | 8, 1, 15 => 0xa838ee072a808020080a8380c02008d1400081f0541c070300802128000541c070304ce0007002441c0703008022370a8380e0601005e60080a8380e06011c1f20080a8380e0601214020080a8380e0601004462280a8380f0e0300802008000002a0e03818261263a0541c0703008e0008001d02a0e0381804017048380e060100524008048541c0703004d80080a8380e0600a48d8008
  | 8, 2, 0 => 0xa8380e0680008020081f0541c0703008020080a83b500703008020080a8380e065680c040183a0242a0e03818040180a8380e06010042e1283a0541c0703004d80080a8380e060100400d680701c660601004180080001c0c020085c180070a8380e0656808020080a81c0c57010042e0080a81c0c03010042e0080a8380e0680008021280a8380e062b8090a0180a83ae0060100468008
  | 8, 2, 1 => 0xa838480703008021280a8380e062b808021780a8380e06ab008e00080a838220703004260080a8380e0601006160080a8380e06011c17c008000541c07031c0d8007
  | 9, 0, 0 => 0xa8380e060100468008648541c0703008020080a8380e0601004006780a8380e062b808020080a8380e0601808020080a9181c0703008020080a8380e0601004002380a8380e0601005440080a8380e0601004001280a8380e330300802008000540e06010042e0070a838480703008020080a8380e6d0300802008000541c07010041a0070ab101c0703008020080a8380e4c0300802008
  | 9, 0, 1 => 0x810541c0703008020080a838220703008020080a8380e06ab00802008000541c0703004d8007000541c0703008e0007000541c0703004260073a0541c070300802008048541c0703008020080a8380e060100524008000541c070315c04017000541c0703008020070a8380eb203008020080a8380e0601004e0008000541c0703008021270a83a1e070300802008498541c070300802008
  | 9, 0, 2 => 0xa8380e06010042e0080a8380e060121402008001d02a0e0381804017
  | 10, 0, 0 => 0x541c070300802007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 67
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
  | 0, 0 => 0xfa3e52fe83ff83f947f53f29ff85795f84be5fe392fe25f95fcff315757bde5f3cff69aed2b535927ffffdad6fb6da47ffffea57f36c0aa2a509683fc025944b52b29fe0665994e593c96f96572d7acbe4fd5757bde5f3cff79eef3b73d9e7ffffffffffffff90422000080000
  | 0, 1 => 0xffffffffff6d2082110000400007fe0427ffe9211fffc001fff490143503da0d00e3680ed035018066000001bfdb6df80000007ffdb7ffffed6ffff6d23fffff53fffb607fffffdbedfeb841088000200003fffffffffdb48ffffffffffed81ffe75bd66f25bffffcb5eb2f93f
  | 0, 2 => 0x3f7b0002dbdc0007ffc0016dfffffff900924816feadf80009203fffffc8049240fffffff0004901ff8109fffa4847fff0007ffd240449129492492dd24aa4ad49649faaeaf7bcbe79fe41088000200003ff02108040000fffe0000000001f47ca5fd06da07f28fea7e536c0
  | 0, 3 => 0xfa3e52216e497ff947f500d7247aa8ad134a401f8d341a50a6800f3fffffc8049240fffffff00049015e55a12f97f844bf896a57f3fc0fa3e52fe83ff82d945b52b29fe05795f84be5fe3801000000200003ff0212df64908fffe000afe24815e57e000049004bf897e0002480
  | 0, 4 => 0xaa2a1086830c025944b52b29b607fff6b7fffffd1fffffa9fffffc15757bde5f3cff69aed2b535927ffe7fe5ff97ffe7ff8ffe7ff3ffcffffff2012490082110000000007fe0427ffe92104108000020000332cca72c9e4b7df7bbfffefffff5e57e12f97f8e4bf897e57f3fcc
  | 0, 5 => 0xaf008097c924225fc0002bf89207fff6b7fffffd041088000200003baece73e9e7b7df7bbfffeffffeababde62b1e2e10422000080000fa3e52b683fd03f947f52b29fe00280f008a4783823c04704783c33ff0213fff4908fffe000fffa4815fd77b0ffe18fc3df877c7bf0cf
  | 0, 6 => 0xfa3e52fe83ff83f947f53f29ff87fffffdbedb691fffffff5fcdb0332cca72c9e4b7492a92b525927e0b835a02f800f80d701581ac00ffa0000fe812403f940003f289205795f84be5b6112fe25f95fcdb03ff0213fff4908b7f4000afe2481ff8109fffa4841042dff8082dbf
  | 0, 7 => 0x55d5ef20104101a6bb4ac00000055150843418601bef77fffdffffd5757bde5f3cff30c46102181e00ababdef2f9e7fb4d7695a9ac93f05c1ad017c007f7b56f53f69ff85795f8241325472fe25f8a0392cfe8f94bfa0ffe0fe51fd4fca7fe1996653964f25ba495495a92c93f
  | 0, 8 => 0x55d5efa6914501e7bbcee308a207fff6b7fffffd1fffffa9fffffc3ff0213fff4908b7f4000afe2480ababdef2f8c2410422000080000aaea5d96b7fc0e597cb5eb2ffe1f75d9ce7d3cf6f9e773dfbcfe7fffffffc8049240fffffff0004901fffffef2fdf7ffffffffa9aedbf
  | 0, 9 => 0xffc084fffd2423fff8003ffe9207ffffffffffffffffffffffffffc1407804523c1c01a00280341219f47ca440049207f28fea0002480ffc084fffd2423fb50003f689207fffff90092481fdabfa80009203fffffde5fbefffffffff0104900ababde402082010422000000000
  | 0, 10 => 0xffffffffffffffaebf5af5d7c9fffe0427ffe9211fffc001fff4902bcafc25f2ff1c96d12d4ada7f81fffffe40249205b6ab6a0002480af2ad097cb6c225fc4b52bf9b607fff6b7fffb69041088000200003becea77fbedbfdffb96bffff6ffff8109fffa4847fff0007ffd240
  | 0, 11 => 0xffffffb7dbfd73ffffffebf9fe67fe0427ffe9211fda8001fb4490332cca5249a4b7492a92b525927ff47ca5fd07ff05b28b6a5653fc0fffed6ffffffa3fb57f53f69ff87fe0421008496ffffc00000024fd5757bde5f3cffa6954c48d26180ababdef2f9e7fbcf779db9ecf3f
  | 0, 12 => 0xfa3e52fe83ff8080010000000007d1f297f41ffc0425485604b003fffafd3fffff1cffff2fcfffff99fffffffffffffdbfab7e57f3fcc0501e01148f07002000000400007fffffffffffff6daada95b4ff03fffffffffffff20844000100001ff8109fffa4845b6a00056d1240
  | 0, 13 => 0xfffffffffffffe9a55312349860224894a492496eb2d5676e5b3cfffffffffffffffb7f56fcafe7f986699ac69b0da41a6a34a14d06c055d5ef797cf3fde7bbcedcf679fffffffbcbf7dfef3dde76e7b3cfffffffc8049240fffffff00049015454210d061802cb559db96cf3f
  | 0, 14 => 0xfffffffffffffffb57f53f69ff82aeaf7bcbe79fef3dde7602010000000021a04100df7bbfffeffffe00000000000006fbddffff7fffffafe5f20124903f97ff5c0012407fe0d6fffe923ffffc057fff493c17021005f000801ae00003580015454210d06180430886246130c0
  | 0, 15 => 0x129000092dc00000ac00049ffffffffffffffe4108800020000143503da0d24f7680ed03501927eababdef2f9e7fbcf779db9ecf3f55d5ef797cf3fde7bb4adcf659ffffffffffffffe41088000200003ff523ffff49eb20844000100001992253964b25be595495eb2d93f
  | 1, 0 => 0xfffed620124903fffff500012407fffffffffffffdf7fbdfbefe7fffffffffffffff79eef3b73d9e7fffabdffffbeffffff2007ffd240000000000092df7deeffffbffff99a66b1a6c36906188c204301803fffffc856925cfffffff0344919fffffffffffff90422000080000
  | 1, 1 => 0xfffffffffffffe9a55312349860665994a493496f96572d6a4ba4febcafc25f2ff1c97f12fcafe7f99ffabdffffbeff90422000080000af2bf097cbfc225fc4bf2bf9fe07ffffffffffffffdabfa9fb4ffc3fffffffffffff79eef3b73d9e7eababdef2f9e7f90422000080000
  | 1, 2 => 0x37deeffffbffffaae0423cbe1010f3dc000e7b080143503da0d00e3ff7fffffeffffffffffef2fdf7f90422000080000ffffff797efbffffffffdcf77dfaaeaf790082080f3dde760001003ffffffffffffffffffff0104901fffffff6fff7ff5d7eb5ebaf93f
  | 1, 3 => 0x1144c630586120c311840860300000000000000009255256a4b00ffff0213fff4908ffffbfffffed81dd76739f4f3dbe79dcf7ef3f9ffffffffffffffffaebf5af5d7c9ffffffffffffffffffffffffffffffffffffffffff2084400010127ea02884f001e7034006802800930
  | 1, 4 => 0x55d4c6797cf3a082110000400007feaf7bcbe79fe4108800020000332cca72c9e4b7cb2b96bd65f27ffffffe40249207f6afea0002480fffffffffffffffffffffffffffa80a213c0079c0f081e20e103cc2bfaff65ffff1f97ff2ffaffff9e0a0340029000e00d001401a000c
  | 1, 5 => 0xffffff797e692082110000400007ffffffffffeb841088000200003fffffffffffffb6d56d4ada7f81ff8109fffa4847fff0007ffd240ffea94ffff2c23fffc313fff9607feaf7fffefbfffffde77fff7dfebcafc25f2ff1c97f12fcafe6d81996653964f25be595cb5eb2f93f
  | 1, 6 => 0xb2d5676e5b3cfebcafc25f2ff1c97f12fcafe7f99ffffffffffffffffffffebafdbfffffffb7dbfd73ffffffc0412407ffffffffffffffffffffffffffc1407804523c1c11e023823c1e1800000000000006fbddffd773fcc
  | 1, 7 => 0xffea94ffff2c23fffc313fff960550000434082010c2000118441015757bde5f3cffffffffffffffff9966539f4f2dbe595cb5ef3f97fffd5effffdf7fc8211000040000286a07b41a01c6d01da06a0300cebcafc25f2ff1cdffbbffffffffe00000000000004bb897e5773fcc
  | 1, 8 => 0xfffffffffffffc92512102480607ffffffffffffe6188c204303c03ff0213fff4908ebae000d75a001fffffffffffffffff2007ffd2400000000000000004a80ac0960078000000000000028a05285141b000004a40000017df7bbfffeffffff47ca5fd07ff07f28fea7e53ff0
  | 1, 9 => 0xffd4c6fffdf7a08211000040000001fbd80016dee0003ffe000b6fd5756bda5f00ff20844000100001f47ca56d07fa07f28fea5653fc0ffffffffff6d23aebf5af5d78000015080001040000021880008203fffffffa4ffe0ffffffffca7fe15e57e12f97f8e4bf897e57f3fcc
  | 1, 10 => 0xffd5effffdf7fffffb4afffedbfd515084341860000000000000003fffffffffffff208440001000000b835a92f805f80d7015a9ac03ffa3e52fe83ffdff947f53f29fffa86a07b41a0080d01da06a0300015757bde5f3cff20844000100001f47ca5fd07ff07f28fea7e53ff0
  | 1, 11 => 0xfffffffffffffc82110000400002aeaf7bcbe79fe63c8c704783c31570211e5f080820840000100000ababdef2f9e7fbcf779db9ecf3fffd486fffd27a3fffb403ffe93802e0d680be003e935d256a6b00fffcffcbff2fffc20804000100001ff8109fffa4d5ffff0007ffd273
  | 1, 12 => 0xffffffffffffffffffffffffffffd1f297f41ffc1d403a81a80e4c3fcffcbff2fffcb7f16fcafe7f99ffffffffffffffdf7fbdfbeff3f003f7b0002dbdc0007ffc0016dfaa4ab5bc9279eef2d5e76e5b3cfd570211e5f080869ae00053580000000000000000430886246130c0
  | 1, 13 => 0x37deaceffbefbfaaeaf7b49a69eef3dde76a4b34fd5746b5e5f2cbf79ee92b73d967ffffffffffeda47ffffff8082480fffed6ffffffa082110000400007d1f295b41b681fca3fa9594db03e8f94bfa0ffe0fe51fd4fca7fe1bbefdff6ffe7f90422000080000
  | 1, 14 => 0xaf2bf097cbfc720e841a21d1c860000000000000020804204101803ffffffedffeff20844000100001996653964f25be595cb5eb2f93f55d5af697c03fda6bb4ad4d601fffffffffffffffd75fad7aebe4fffffffffffffff2084400fda36e1ff8109fffa4847fff0007ffd240
  | 1, 15 => 0x50d40f6834038da03b40d406019d795f84be5fe392fe25a95fcff03ffceb7fffedbfffff96bffff6fe892252924925ba495495a92c93faa2a1086830c0208041021018007d1f297f41ffc1fca3fa9f94ffc2a8a8421a0c30086110c48c26181ffd5a9fffff847fff96a7ffffc0
  | 2, 0 => 0x50d40f6834038da013401400018001fbd80016dee0003fa8000b6c000000000000000000000fefb6fe8b23d2b2d9e5facf559db9ecf3faf2bf097cbfc725fc4bf00412407ffffff59bedeffffffffacbf6fffffffde5fbeffebafd6b535d27fbbefdff6ffe7ff5d7eb5ebaf93f
  | 2, 1 => 0xfebf7bffa7ffdffdefffffbffffff9ff97fe5fff9ffe3ff9ffcfff3fffffffa4db40ffffffffca6d815e55a12f97f844b6896a56d3fc055d5ef797c6121e7bbcedcf6300000a05800001c60001a0600000cc0000000000000df7bbfffeffffea1a80cd0680703407680280c030
  | 2, 2 => 0x37de8003fbe9207ffffffffffffe4108856020003ebcafc25f2ff1c97f12fcada7f81fffffffffffff90422000080000fa3e52fe83ff83f947f53f29ff87ffffffffffffe41088000200000cd1318d36194834d461029a0c80007ef60005b2a0000fff8002d8c
  | 2, 3 => 0xfffffffffffffc8211000040000665994e593c96fb6d76f7edbfcfccd3358d361b4834d469429a0d81fffffffffffff9042200008000055d5ef797cf3fde7bbcedcf679fa86a07b41a01c6d01da06a0300cffffffedf6ff5cebafd6b8747219ff8109fffa4847fffdfffffffff
  | 2, 4 => 0x4824028c00000014060199104080240060028a05285141b03ff0213fff4908fffe903fffa4e7dd76739f4f3dbe595cb5eb2f93fffc084fffd2423fff80afffe927d795f84be5fe392ff65ff5ffff3ebcafe65f2ff1f97f12ffafe7f9ffffffffffffffffffeb5ffffb7f
  | 2, 5 => 0xfffffffffffffe9a553100410407fffffffffffffd75fad7aebe4fc0000037fb6dbf0000000fda36e1ffffffffb7ffe10422000080000ffc084fe912403fff8003f289207f9f697fe5ffd1ffe3fa9ffcffc3fffffffffffffa6954c48d26181fffffffffffffffffffffffffff
  | 2, 6 => 0xeebb39cb279adf3cee7bf597cdfe65994e593c96f9e773dfbcfe7fffeffefffbfffffffbffffffffff5fd77b0ffe18fc3df877c7bf0cffffffffffffffffffffffffffffffea47fffe93d7fffda07fff49cd430011a0d0000680e0005018001ffffffffffffff5d7eb5ebaf93f
  | 2, 7 => 0x55d5ef797cf3fdf7fbefdefe7ff806006801a0006001c006003000d5757bde5f3cff79eef3b73d9e7ffffffffffffff90d721581ac00f05c1ad017c007c02100000400007fffffffffffff6feadf95fcff31575319e5f3ce879eef1073d9e6044102009001806fbddffff7ffff
  | 2, 8 => 0xaa2a509683fc037deeffffbffffa24894a492496f96572d7acbe4fc451318c161848208440001000015fd7fb2fb7f8e4bff97fd7f3fcc5515e27948f3f1e783ce1cf079e7ffffffffffffe410a9880208203ffffffffffffffffffffffffffff47ca5fd07ff07f28fea7e53ff0
  | 2, 9 => 0x92dc000000000049fd795f84be5fe392fe25f95fcff300000000000000df7bbfffefed8000000000000006db5dbdfb6ff3ffffffffffffffc82110000400007d1f297f41ffc1fca3fa9f94ffc3fffb5bfffffe8fed5fd4fda7fe1ffabdffffbeff90422000080000
  | 2, 10 => 0xaf2bf097cbfc725fc0002bf89206efbf7fdbff9fff7dfef7efbfcfebcafc0452be1c97f12fc23c5f180018a40000920000034a0000480ffffff797efbffffffffdcf77df8000200800780020804204103c001706b405f001f01ae02b035801fffa98dfffbef47fff7887ffdf70
  | 2, 11 => 0x6ffc0016dffffffffdbffdfffffffffefbfefc0055ac00034f70000f3b0001a7fbbe75bf6ff65ffdf7cb5fbefb3f003f7b000249000007ffc001240775dbcefd3ff6fbef77fffdffffe348f824d2fc1c93e1278a7c7e19b96ed7f64fe7bfdb5fbdfb6ff3f
  | 2, 12 => 0x37946f53f29ff87fffffb41b25c7ffffffea0392cebcafc20c0f61497f12fc8647b180000010d0208000000004611040fafe1feeb70f8fb87f71f70f879ff5fbdffd3ffee40008000000003fffffedf6ff5cfffffffafe7f99fffffffffffffffffffffffffff
  | 2, 13 => 0xffffff20124903ffffffffbffffd795f84be5fe392fe25f95fcff33facca7fe9edb7ff7b96bfeff6ffffffffffffffffffffffffffffffffffffffffffffffbcefffefbf80000000000001bef77fe0009202bc8e825f2ed1c97f1068afe7699ffffffd66fb7bf5d7eb5eb2f93f
  | 2, 14 => 0x50140268000381a0034014000187fffffffffffffffffffffffffffffceb7fffedbf20840000100001f47ca5fd07ff03c207883840f30ff3ff2b7cbfd73ffc7ff2bf9fe62aeaf7bcbe79fef189e20e303cc00000000000000480a9035018067df77f3bfdffdfeffddfffffffff
  | 2, 15 => 0x55d5ef797cf3fde7b9001cf61007ffffffffffffffffc8000200002a8a9425a0ff0000000000000001ffffffff6fffbfffffffff7ffffdcf72feb3793dfacbf5af597c9fffffffffedfff9fffffffffcfff3fcffcbff2fffcfed1fd4fda7fe15c56e12f07f8a4bb897e5773fcc
  | 3, 0 => 0xfffffffffffffffb57f500412407ffffffffffffffffffff5fcff33fffffffffffffffffffffda7fe00056e00005b0a000097e0002d8cffffff7812fb83ffffffdc217d87f95f87fe5fe39ffe25f9ffcff33fffffffffffffffffffffffffffffffff6fb7fae5bfab7e57f3fcc
  | 3, 1 => 0x5c1ad017c007f7ffefffffffff882203100800804008800000000000000165b2cbf000000073d967e0b835a002000000d70158000000ffd5ef797cf3fffffbcedcf679ffd15287f41fe01fca25a9f94ff03fffffffa4ffe020844000000001fffffffffffffff6a2007ed1240
  | 3, 2 => 0xfffffffe93ff83ffffffc0012407fffffbcbf7dffffffffee7bbefc00f948000b6e00001fd40005b60a1a81ed06807190022000000000af01e097c9f4725fc08e2bf8fa60000006ff6db7e00000000200003ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 3, 3 => 0xffffffffffffa3ffffffffffff87fffff90bf24bfffffffe06b923ffafdeffe9fff7eb2bd6bd65f27ffffdadffffff47fff2007ffd240ffd5effffd6523fffbcefffeb207fffffff49ffc1fdabfa9f94ffc3ffafd3fffff1cffff2fcfffff99fffffffffffffffffffffffffff
  | 3, 4 => 0xffffffffffffffffd7ff3ff9ffe7fffffffffffffffffffffffdb01570791e5f3c1c79ee23873d9e19fffdadfd27ff07ffffea7e53ff022081004800c0010402102080607ffffffffffffef189e20e303cc3fffffffffffff79eef3b73d9e7ffffffffffffffbcf779d8080400
  | 3, 5 => 0x1fffffffffffffffffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf03c00fc03ff83f007e03e01ff80781f801e1fe3807e00f80fcff3000039ce071c6d00000000000001fff80007800007ffffc003f00000000000003fc000000000001fe06659846191c12586130c58c2e0a800039ce071c6d38e671931c8e2bfffffffffffff80000000000000
  | 0, 1 => 0xfffffffffc000000000000000007fe0007ffe0001fffc001fff0003c3f03ff0f00e3fc0ff83f818066000001fffffff80000007fffffffffc00fffc0003ffffe03ffe0007fffff81e1fe3800000000000003fffffffff0000ffffffffff8001ffe61186470497fffc31630b82a
  | 0, 2 => 0x3fff0003fffc0007ffc001fffffffff8000000007e00f80000003fffffc0000000fffffff00000001e000077b80001dfb0001bf40000000000000000000000000000000000739c0e38da00000000000003ff00000000000fffe0000000001e07801f8000007e00fc07c00000
  | 0, 3 => 0xf03c0003fc007ff007e001fe007ff9ff87fe001f9ffe3ff9ffc00f03c0fdc00000003bf677d00000001e00000787f8001f800003f3fc0f03c00fc03ff800000000001fe00781f801e1fe3800000000000003ff00000f00000fffe00007e00001e07e0000000001f803e0000000
  | 0, 4 => 0xffff18c7e38e4bffffffffffffff81e007e0fffc1f803f01f00ffc0000000e071c6000000000000001fe7fe1ff87ffe7ff8ffe7ff3ffcffffff0000000000000000000007fe0007ffe00000000000000000332cc230c8e092fffffffffffffe1e07e00787f8e01800300303fc8
  | 0, 5 => 0xf000003c000000fc00001f80007ffe007fffffc000000000000003fffc631f8e392fffffffffffffe0001ce0000e0600000000000000f03c000003fc03f007e00001fe0787e746210391d89d313593a1c983c0000ef7000003f000007e0001e079cf883f1c6e273c4ce4e78e5
  | 0, 6 => 0x3803fd80e001c00c01fe87fffff81e00001ffffffe0fc000332cc230c8e092000000000000001f87fe07f800f81ff03f83fc00ff00000fc000003f000003e000000781f801e0000007e00f80fc0003ff0003fff000003f000007e0001ff8001fff80000000fff8003fff
  | 0, 7 => 0xe70000000000000000000007fff8c63f1c725fffffffffffffc00039ce071c6d00000000000e000001ce7038000000000000000000fc3ff03fc007ff007e03e01ff80781f87e1e01c607e00f9f0300cc000000e00ff6000000000007f80180600060700800000000000000
  | 0, 8 => 0xe7c7e38e48e399c6738dc757ffe007fffffc1fffff01fffffc03c0000ef7000003f000007e00000001ce70380000000000000000000c00f003ffc0c003800c007fe1ffff8c63f1c7258e331cd9c6e3abc0f39c0000000fce7f990000001fffffe7038e36fffffff8000000
  | 0, 9 => 0xffc000fffc00030fe00031fc0000781fb9deffefa07e00f80fcff300003800001c0c00000000000001e0780000000007e00fc00000000ffc000fffc0003f000003e000007fffff80000001f803f000000003fffffce071c6dfffffff00000000001ce000000000000000000000
  | 0, 10 => 0xffffffffffffff0c2618b185c157800007e0e0001f800001f0000003c0fc00f0ff1c00000000007f81fffffe0000000000000000000000f000003c000000fc00001f80007ffe007ffe0000000000000000033ecc230f8e092c3f9862c7f7055e00001f8380007e730007ce4000
  | 0, 11 => 0xffffff03c3fc73ffffffc1f9fe67800007e0e0001f800001f00000332cc200000000000000000000000000007007fb000000000003fc0f03c00fc1fff83f007e03e01ff87fe0000001fffffffc000000fffc00039ce071c6dc7198e6ce371d40001ce7038e3680000000000700
  | 0, 12 => 0xf03c00fc03ff800000000000000781e007e01ffc007fc0fe0ff003fff0fc3fffff1cfffe07cfffff981e07ee77bffbe81f803e03f3fcc0000e00000703000000000000000000739c0ffeda0000000000ff0000039ce07ff6d00000000000001ff8001fff800000000000000000
  | 0, 13 => 0xffffffffffffff1006203201c700000000000000071cce326391c57fffffffffffff03f007c07e7f986699ee79b8fb69e7b3ce9cf47d50000e7381c0000e399c64c720007fffff9c0e38da71cce326391c57fffffc0000000c3f987e0000001fffe318fc71c91c7338c98e4715
  | 0, 14 => 0xfffffffffffffff007e03e01ff80000739c0e38da71cce3200000000000031f8e392fffffffffffffe00000000000007ffffffffffffff0fc0f00000003f03fe0c0000007fe1fffffe003ffffc0fffff003c3f00000ff000003fe00007f8001fffe318fc71c9638cc73671b8ea
  | 0, 15 => 0x3ff0003fffc00001fc001ffffffe73ffffffda00000000000003c3f03ff0ffffffc0ff83f81fffe0001ce7038e36807000c00e07040000e7381c71b4e398000c720000781fb9deffefa00000000000003fff03ffff00e300000000000001990001864000061840006308000
  | 1, 0 => 0xfffc0000000003ffffe000000007fffffffffffff8e331cd9c6e3abfffffffffffff38e671931c8e2bff81cffff8e36ffff0007ffc0000000000003fffffffffffffffff99a67b9e6e3eda71cce326391c57fffffc0f0001cfffffff07e0019e079cff83fff680000000000000
  | 1, 1 => 0xffffffffffffff1c6639b38dc756659840000000186130c40000000000380000ff0c00e001801c7f881e01ce77b8e36800000000000000f03f003c3fc000fc01f01f9fe0781e73fe0fffdbf803f01f00ffc3c0f39ff07ffed38e671931c8e2be1f9dff878e7780000000000000
  | 1, 2 => 0xf0fc08c420020bfffffffffffff8000001c0e000071cc0006390003c3f03ff0f00e3fffffffffffffffffffe7038e3680000000000000ffffff381c71b7ffffffcc7238a8000738000000071cce320000003ffffffffffffffffffff0000001fffffff67fe7fe184c31630b82a
  | 1, 3 => 0xe7381c71b4e399c64c7238a80000000000001ffffffffff00ffff0003fff0000ffffffffff8001f97e118e471c96384c71670b8eaffff08ffffffcb0c2618b185c15781e73fe0fffdbf803f01f00ffc3fffffffffffff00000000007ffe0000007000e3000000000000000
  | 1, 4 => 0x381c718000000000000007fe0739c0e38da00000000000000300c000c0e01003000600607011e079ce00000007e00fc00000000f03ce7fc1fffb7f39fe67e73ffa8000001c0038c07000e006001c403f0ffc0ffff1f03fe07f07fff9e1e07e0078000e01f803e03f000c
  | 1, 5 => 0xffffff381c000000000000000007ffffffffffe3800000000000003fffffffffffff00000000007f81fff811fff80417fffc417ffc022ffff18fffc0003fffe39bffe0007fe073fffe38dbfffce33fff1c543c0fc00f0ff1c03f007c07e000180600180070406000c006003820
  | 1, 6 => 0xf0fc08c420020b102620b2040110000000000000071cce326391c543c0fc00f0e01003f007c07e7011ffffffffffffffffffffe30b82affffff03c3fc73ffffffc0000000781fb9deffefa77ecefa6fdff740003800001c0c00e001801c0e0800000000000007ffffff83f3fcc
  | 1, 7 => 0xffff18ffff8e4bfffe39bfffc757fe00063f000018e300019c6000000039ce071c6dffffffffffffff9966118fc71c96184c31671b8eaffc0e7fffc71b400000000000007fff8ffffe01e7fe3ffcffc700ec3c0fc00f0ff1cfffffffffffffe000000000000001f803e03f3fcc
  | 1, 8 => 0xfffffffffffffc10402102080607ffffffffffffe00000000001c03ff0003fff0000c308000c610001fffffffffffffffff0007ffc000000000000000000ff81fc1fe0078000000000000079ecf3a73d1f54000ffc000001fffffffffffffff806001f007ff07c00f807803ff0
  | 1, 9 => 0xffc000fffc71800000000000000001e738001ffda0003f32000ffd7fffffffff00ff000000000000000000000007f801c003800003fc0fffffffffc00030c2618b184000001f8c0001c72400031cc000e3abfffffff00ffe0ffffffff807fe01e01c00787f8601f800c03f3fc4
  | 1, 10 => 0xffc0e7fffc71b7fff8003ffe0007fff8c63f1c724000000000000033ecfffeffffff000000000000001f87fffff807f81ff03ffffc03ff03c00fc03fffff007e03e01ffff87e07fe1e0001f81ff07f0300003f0ffceff1c7f00000000000001e00001f807fb07e003807c03fd0
  | 1, 11 => 0xfffffffc1fffb400000000000000000739c0e38da01c00300381c10000000e070000000000000000000000007038e301c7338018e4710fffc00fffc0383ffffe03ffe01807e1ff81fe003fffffffffff00fffcffc3ff0fffc00000000000001ff8001fff8071ffff0007ffc033
  | 1, 12 => 0xfffffffffffffffc27f8bf85ffd781e007e01ffc18003001800e083fcffc3ff0fffc03f007c07e7f99ffffffffffffffdf7fbdfbeff3f0003f70003fdf40001df4001fee8000001c0038c07000e006001c40000000e070000000000000000000000000000000638cc73671b8ea
  | 1, 13 => 0x3fff9c67ffe38a8000738000000071cce320000000000000e07000038e600031c8001fffffffff80007ffffff8000000f03c00fc1fff800000000000000781e0000000001f803f000000003c0f003000ff80fc01f80c007fc19967dff67fe7f80000000000000
  | 1, 14 => 0xf03f003c3fc700c00180181c040000000000000071cce326391c57ffffffecffcff00000000000001f9fe118e470496384c71670b82afffffffffc03fffffffffffe01fffffffffffc12586130c58c2e0abfffffffffffff0000000f807fe1ff8631fff80097fff0337ffc00a
  | 1, 15 => 0xf03c07fc1c0387f01fe07e020188781f801e1fe3807e00000fcff03ffcc23fffe092ffff862ffff05581601180400416004c016008022ffff18c7e38e4b0c2618b185c157fff8c7ff1ffe5fe33fcdfc6ffebc0f003100e380c401880c8071c1ff8001fffff807fff0007ffffc0
  | 2, 0 => 0xf0fc0ffc3c038ff007e03e00018001fff8001fffe0003f00000ffc000000000000000000000ffffffe0001c00000e06007000c00e07040f03f003c3fc700fc01f00000007fffffe191c125fffffff8c2e0abfffffce071c6dc30986200000019967dff67fe7fe184c31630b82a
  | 2, 1 => 0xfcbf08ff23ffcbfc27f8bf85ffd0781f81de1fef877e0ef86fcff73fffffff000000ffffffff8000001e00000787f8000000000003fc00000e7381c0000e399c64c72000001e07800001c60003f0600000cc0000000000000fce7f99f9cffebe1f801f8780707e07fc07c0c030
  | 2, 2 => 0x3fff8003ffe0007ffffffffffffe00000fe000003c3c0fc00f0ff1c03f007c0007f81fe7fefffbfffe80000000000000f03c00fc03ff830006003001ff07fffffffffffff88131059020088cd039cf371c6d3cf671939e8e2a007ffe0007f8e0000fff8003fcc
  | 2, 3 => 0xfffffffffc71b400000000000006659846191c125f7dfef7efbfcfcc0339cf071f6d3ce679939c8fabfffe11ffffff900000000000000f0fceffc3c73bff3bfe6fe7639b8000039c0e00c2700ce026010047fffffc0f0ff1cc3098620607011ff8001fff80007fffffffffffff
  | 2, 4 => 0xfc3c038c0000003e0601999a6080260060079ecf3a73d1f57ff0003fff0000fffff83fff8067fffe318fc71c96184c31630b82affc000fffc0003fff81ffffe0078781f801e1fe3807fc0fe0ffff3c3c0ffc0f0ff1f03f007f07e7f9ffffffffffffffffffc317fff82a
  | 2, 5 => 0xffffffffffffff1c663980000000781fb9deffefa06000c00c0e020000003fffffff0000000f807fe1ffffffff87ffe00000000000000ffc000fc000003fff8003e000007f9e007fe1ffc1ffe3f01ffcffc3fffffffffffff031006406271900001ce703ffb69c7338c98e7fd5
  | 2, 6 => 0xffff18c323824b1c6639b185c156659846191c1258e331cd9c6e3abfeffe3ff8fffefff9ffefff7ffdffffff8fff1cfe3ffc7fe7ff8efffffffffffffff0fe61fb1fdff77ffe07fffe01c7fffff07fff00cfc30003f0f0000fc0e000f818001f97fdffe7ffffe184c31630b82a
  | 2, 7 => 0xe7381c71b4f3d9e74e7a3ea806007801e0006001c006003000c00039ce071c6d38007003000e21fffffffffffff81ff03f83fc00f0fc3ff03fc007c00000000000007ffffffffffffe06000c00c0ff20000000e071c6038e670031c8e2066982009801807fffffffffffff
  | 2, 8 => 0x3fc03fffffffffffff8000000000000186130c58c2e0a800039ce071c6d000000000000001f87fe0787f8e01ff03f83f3fcc0000e0380071b0e381c60c7038a7ffffffffffffe00031cc000e3abfffffffffffffc309862c617fd5e07801f800e307e00fc07c00710
  | 2, 9 => 0x3fffc0000000001fff87e1fc01f1fe3c07f00fc0feff380000000000000ffffffffff800000000000000007df7fbdfbeff3fffffffffff82480000000000000781e007e01ffc07000e00600ff43fff003fffffe0fc01f80f807fe1e001cff838e3680000000000000
  | 2, 10 => 0xf03f003c3fc700fc00001f80006659f7fd9ff9fff7dfef7efbfcfc3c0fc00001c0c03f007c01c0e080019ee0000fb680003ce80007d50f03f7381c71b4efd9df4c7238a8000000000380000000000001c0000039c007000d00e601901c800bff8001fff8e307fff3807ffc710
  | 2, 11 => 0x7ffc001ffffffffffd9ff9fffffffffefbfcfc00039c0001c6d00007190000e2b996611f67f0497df7c317bef82a003fff000000000007ffc0000006659846191ff2586130c58c2ffa8300f800c0fc1c03e007807c7e19996611f647e797d84fb17b0bf3a
  | 2, 12 => 0x3f007e03e01ff87ffffffe1e01c7ffffffff0300cc3c0fc00c0e01003f007c06070100000018fc71c90000000671b8eaffff1fffff8fcffc7ff9ff8fc7dfe5f847f91ffe4000000000000003c0fdc0f0ff1c3bf677d07e7f99fffe11ffffff97fffff17fffffa
  | 2, 13 => 0xffffff00000003ffffffffffffffffffc63f1ff3d8ff31fd9feffbbf2cc23fc8e092ff09862fe17055fff9cfffffff6fffffccffffff5fffffffffffffffff9c67ffe38a80000000000001ffffffe00000003c0c000f0e01003f006007e7011ffffff86470496184c31630b82a
  | 2, 14 => 0xf03c00fc000383f007e03e000187e5ff7ff9fffffffdfff7ffbffffffcc23fffe09200000000000001e07801f807ff01c003801800710ff3ff003c3fc73ffc7ff01f9fe60000739c0e38da7000e006001c400000000000000fc0ff83f8180679f67f187c7fcf61fcc3f63fbfee
  | 2, 15 => 0xe7381c71b4e398000c720007ffffffffffffffffc0000000000000000000ff0000000000000001fffffffe47ff97ffffffff0bffafcff0fff3f83cffc3ff8ff87c1dffffffffe1fff9fffffffffcfff3fcffc3ff0fffcfc01f80f807fe01806000607f8801800300303fc8
  | 3, 0 => 0xfffffffffffffff007e000000007fffffffffffffffffffe0fcff33fffffffffffffffffffff807fe00007e00007f8e000003e0003fccffffff38007183ffffffcc003887f81f87fe1fe39ffe00f9ffcff33fffffffffffff3bf677d37effbbfffffe0787f8e01f803e03f3fcc
  | 3, 1 => 0xfc3ff03fc007ffffffffffffff9826039e0e00c2780cf027010044000000e071c6d000000031c8e2a1f87fe000000001ff03f8000000ffc0e7381c71b7fff9c64c7238af800007e01fe01f800001f00ff03fffffff00ffe000000000000001ffffffffffffffe000007c00000
  | 3, 2 => 0xfffffffc03ff83ffffffc000000781e739c0e38dbf9cff326391c5400f000000ffe00001f800007fe1e1f81ff878071800000000000000f00e003c070300fc00601f83820000007ffffffe00000000000003fffffffffe092fffffffffff055fffffffff8e36ffffffffffc715
  | 3, 3 => 0xffffffffffff83ffffffffffff87fffff81fe003fffffffe0ff003ff2fc23fc8fff2c309862c617055fff801ffffff07fff0007ffc000ffc0e7fffc0003fff9c67ffe0007ffffffe01ffc1f803f01f00ffc03c0fc0ef7ff1c3bf607c37eff99fffffff83fff6ffffffffce7ff5
  | 3, 4 => 0xffffffffffffffffc7ff3ff9ffe7fffffffffffffffffffffff0000000380e071c0c38e601831c8e09fff801f807ff07ffffc07c03ff0334c1004c00c0010402102080607ffffffffffffe7000e006001c403c0fdcef7ff7d38e671931c8e2bfffffffffffff9c7338c8000000
  | 3, 5 => 0x1fe7fefffbfffefffbffefff7ffd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 425 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 425 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 425 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 425 then wireAt i else 0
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
  | 6 => 42
  | 7 => 260
  | 8 => 190
  | 9 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe90c3f27e7bab1f1e6be1adee0a651a2d97dee20d71d5b42d4340d4ebdf46d13b3b605e8b09b4353a03cb75c88b9fd25879213e0817b0b297ce15ba57c8810d376f43a81764a6d356ea497d4635f22a45cded5305b6fef5f58cc47fa531129a54acb9f1d3a6f67823902425a3347240531a860362e24b2b6224c11361fed9fc31a6b1c7d198355c215d545ef140f4d650fc838780e64fbb70af10c1a085e677d081034e200d8b246
  | 7, 0 => 0x28945504279654aa264e991d263df8722564635c23981680231f235d231151c222ee679722b3830922a5af5b22776461211c5a1e207d55fa200418631ebb6f221cf51ab41cc6865b1cbc460c1c71e4881b030baf1a1f54ee19f6988819a37236188fd68d17e67a6017c6f8dc17bf34b41720c06616d9da4616d858bd16555d3e16368bbc1464369914445eca13e77ce4134569fd12373fbc120d0f3e10c14a930fc838780facef040f41c54a0e470e660cff68d80bfedf310b30cb8d09380fd407fdaa7407986884072f7f9a06f32c2d060a6a3f05adbcb605521b86053d709504c2aaa00401179902dfb56302dd7276012a99ce00a3ec11005307c6002734cd
  | 7, 1 => 0x5acaf7bb5a85d80d5a34768959927b0c5886daca56de116255ef7543558e6c9d5476faa3532dee8452601cf350f67dc150984c774fd735c54fc1aa684f0792e54e2db7b74ddd2f934cafc42b4ca5cd304bdef1464bd606374aa6d8864a068c1348f7bd5d483e998a47af64b84756a2ed45553f8843f2c6d142610e844231582841f4466341dca50e41ba6c90411876483f2839c23e06d4c33e02b9c43c1464d73bbbf9133a6a70e935abe5083550415f35136af333215d3930f8a7683042d2192ff9c0702e2d2bb72df7d7e62d0125432c59084e2be8b1b12ae907422ab2436d2a5c92ff2a5397032a2fc90329aa0b9029019fa528f126a728e7c89828a985ec
  | 7, 2 => 0x9a9a9c9d9a5ced4f99ce8e8e9983301d9651438291e912f391bc48de9113a2ba8ff1716e8d44168d8c3913258b91cabd8b09eb378ad60dbf8ad0161b890870db88c276268716e6a28610717385c8c0fd85c5752983d00d3183b5fb24837f850d8323c8358159c9f07fd73f5e7fca414b7e840efb7c10c3197c0430ef78a97bdd77d3ada272d6cc9f71945d2770c409cc700cc6636e1219f96dc9ac696da735336bf320536b7f01cc6af397156a5d6d8d6a1e1e1d69d70fb9677801c766627ffd662b2c416615b50d64e7d4c563e0daa36333ab206310ce0162981dbd61fb5dc861c4ca095fd2bb045eda75cf5e7a70745e4f994f5bc1c96e5b2e2a4c5b2597be
  | 7, 3 => 0xf0c94cbfee28c7bfec3f6328ebf8487be9a9c4c8e85b1d81e8250ee7e668c321e619fd63e5baa4dde508af4de04c7110e01c9ac7dec62d1edbef145fda96418bda8dc88ada0ecd72d9e84b16d972d370d6b3e76ed64c5e49d2cf5a4cd2577271cf945f77ceb5270ace143b7dcd679067cd3d5fe9cc29a796cb10e67ec7e0e009c72382e1c5321e52c522a6e1c4cb2b35c40ffb3cc362495dc0786339bf96f89dbf1af14dbcdd7544ba9b00b4b7df36a2b398956eb288bb04b23fc7a6b023b70cadfd3768ac65e7a8aaaa1b96aaa0135fa923d7a4a5b70c88a5a7300ea4d55030a19575cda13bc272a0d8e4b1a025d6c49f0216619de572829d94ea5e9badc0b7
  | 7, 4 => 0xfc778d49fa61d661f8db926ff3fdb067
  | 8, 0 => 0x38e13390378e462f36b8da2f36650291362d840b34f24128343d60ba31e4c1ee2efa42272e4d59812dc2dfc42d0125432badc3472b6edaf129a87ee2299e18fb28c93b4a27b71d742337f35b20caa210209f67771f6c42e51f1de2f31dfd72fb1c4f9d401aea0a4d19d9378519cec2211795e897165c07191526407d143b447a13d5d67113c5c67013741cbf136fccfe12859ef011f56dd8113370610f3fa5900dd52f760dcb36fc0bfe0a830a944c7d0a7c280e0a39349c09b19a3509362f25090539cd089092cb0833f081068a02260542e9eb04d926380449746d03c2c1ef02364b0c0207384501f7827101dbcf08019a688e01203cb5011ae94c0079ee1b
  | 8, 1 => 0x8cf5db5187d44ae6878bfb7780f867437eb1fcf27d7af2fe7c5139427ba151157b9511f57b71e4607b34b1e67abae5c178cb407b789c2ad678684b4e76f5200b73f5bfea712eded3712464306ffb47d66fdeeb236ee24f846bf320536ba28d866905f1de687be4eb650d0185649c97a1640b0b2163e0daa3611f4c955ffebdc45cd9d4965a85d80d5843cc1457071c3856cab36255eec6f455ce8c7e55ca6f1f53a138d55259d3f651e8ca4851e4efb54f47666b4d1f0d0a4b3b30b148729a874732c7a14719203d46710d2045189047437784f04328eb0141579f7d41270551404bf1993ff68f7c3f3c68383f2081f13d4653de3cecc7523c5a87423b7a38d3
  | 8, 2 => 0xfa6270ccf50052a3f4ea3e47f3b5d1abf11ca230f0ca0198f023cf4bed818c1ce8250ee7e6c9add1e10494cfdfdc66f4dd4e61d9da96418bd51ac2fbd0a58c92cd80cb62cd087d4bcbf8a2e1c88e04d1c74fc98cc749d4ecc625c1e1c56e85b2c4fea445c2f82f95bf932072be137c31bca76cc7bbaadb1ebb055daaba84f501b995bea1b8d96746b873dd03b54ee1f2b5416367b4aa20dbb398956eb2f317fab288bb04aec60e88ab2c30bbaa8f5ebaaa179779a9167427a87d0737a1f93924a19575cd9f8059509d74f3089d31aa1e9c2db8489983301d96a4d8cf95a5e40292e93b1e92e0a5cc92b76c1d92358d3090bdf7528d705020
  | 9, 0 => 0xcd087d4bb2f317faaa1797793f2081f1343d60ba
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x52804000e5008002805100365402000a01c4000a05080034a01000500a2000a01c4001402880034a01000500a2000702840006050802806a9000500a2000702840006050800340a10002940200050284001a0508000084080849402000a024401400288002801100068142000d028400415008012aa010005012200
  | 6, 1 => 0x34a0100050152000d0284001a050802800a900038142000a01c40014038800280910005414200
  | 7, 0 => 0x2820000018400000a080000000000000000000038400000000100000000000282000050040000050800000000100000000000504000000001000121000000000200000004000508000000001000042000000000000000008000a1000028020000500400000b080000000000a82840000050400000a08000000001
  | 7, 1 => 0x400000000040a1000000a10000000002000000080000001000000020000c2000005040000a00800000e10000000004005004000000000800000020002c200000000080003080000000010002c2000003840000000010000610000000004000000040001080001401000000000200000000000a08000140100
  | 7, 2 => 0xc2000000000400000008000a10000004200000000000000000800061000502840000500400000a0800000000100000000000000040000001000141000000000400028400000108000000000000282000000000000000010000210000000004000000040000000800000010021820400050400000a0800000e100
  | 7, 3 => 0x200000000000a08000000001000000020005840000a00800000a100000000020000000800050800000210000028200000000080007080000000020002c20000050400000708000140100002102020000000800000000000610000028200000000080007080000000010000000200058400000a08000014100
  | 7, 4 => 0x28020000000000000508000000002000282000000000400000008001410000000000000000080001080000000020028020000038400000000000000001000282000050040000010800000000000000000000000000000000000141000001c20000038400000a080000000020000000400058400000108000000000
  | 7, 5 => 0x200000004000a080000000000702840000500400000a080000161000001420000000008000a0800014010000000000000504000000000000000020001c20000050400000a08000000001000000000005840000000000001410000028200000284000000000800000010002420000050400000000000014100
  | 7, 6 => 0x2820000000004000000080000002000282000000000800a0080000000010d02840000050400000000000000000000000000000000000000000000e1000002820000000004000a08000014100000042000005840000a00800000000200000000000084000000000000141000001c2000005840000a00800000e100
  | 7, 7 => 0x420000050400000b080000141000002c20000000000000a08000000002000000040005040000a0080000141000002c20000008400000708000000000002802000005040000a0080000000000000420000000004000a080001401000002c200000504000005080000161000002c20000038400000000000002100
  | 7, 8 => 0x50400000108000140100
  | 8, 0 => 0x400000000000b08000000000000000040000000000000000000000000000000000000000009080000000000000000400008400000000080000001000000020000000000000000000a100000000020000000000000000000000000000000000000040000000000000020000000000000004000908000000000
  | 8, 1 => 0x420000000000000108000016100000000020000000400000000000000200000000000084000000000000000000002820000000008000000000000002000000040000000000000000001410000014200000000040000000800000000002c200000000040000000800000020000000000000008000000000000001
  | 8, 2 => 0x2000000000007080000000000000000400000008000000080000000000000040000000400000010000000000014200000284000000000000000010000000000018400000000000000000000000000000000000000010000000000000000000000040000001000000000000000000000000000000000000002
  | 8, 3 => 0x40002840000000000000e100000000000000000000010800000000200000002000000080007080000000000000000000058400000000100012100000000000000000800000010000000100000002000000080000000000000020000000200000004000b080000000000000000000000000000708000000001
  | 8, 4 => 0x8000a080000000000000000200000008000000100000000000000000000000000000000000000200028200000000080000000000000020002c20000018400000000000014100000000020000000400000000000000000028200000000000000000000000000001420000000008000000000000001
  | 8, 5 => 0xa0800000000000000004000000000000000000000000000420000000000000a0800000000100000000000000040000000000000000000000000000008000000000000000000000000004840000000008000000200000000000000000000000000000020000000000000000000000080000000
  | 9, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 1 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 2 => checkCutEntry dom_111 roots_111 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 115 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 115 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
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
private theorem z7_688 : ∀ i, 688 ≤ i → i < 689 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 688 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 689 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336))))) (range_split (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416))) (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512)))) (range_split (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592))) (range_split (range_split z7_608 (range_split z7_624 z7_640)) (range_split z7_656 (range_split z7_672 z7_688))))))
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
private theorem z8_528 : ∀ i, 528 ≤ i → i < 535 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 528 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 535 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256))))) (range_split (range_split (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384))) (range_split (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448)) (range_split (range_split z8_464 z8_480) (range_split z8_496 (range_split z8_512 z8_528))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 35 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 35 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (7087596054371532941120222224163764087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_95944__k11_aux

theorem PEqualNP.Outside.V_meta_95944__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7087596054371532941120222224163764087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7087596054371532941120222224163764087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95944__k11_aux.upper, PEqualNP.Outside.V_meta_95944__k11_aux.lower⟩
